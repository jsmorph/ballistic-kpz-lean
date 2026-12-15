module

public import KPZ.Corner.Peaks.Output
public import KPZ.Corner.Peaks.Time
public import KPZ.Corner.Translate

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Peaks

open KPZDirectedLandscape.TASEP

open Reference ReferenceCompact KPZDirectedLandscape

variable {k : ℕ} (h : PackedWedge k) (t : Positive) (x b : ℝ)
  {κ : ℕ → ℕ} {Q : FieldLaw} {γ : ProbabilityMeasure Draw}

def score (n : ℕ) (z : Environment) (i : Fin (k+1)) : ℝ :=
  b + (between (source h (mesh n) i) (target h (mesh n) t x b) z -
    duration (mesh n) t)/(2*(n:ℝ))

def value (n : ℕ) (z : Environment) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (score h t x b n z)

theorem value_le {n : ℕ} (hn : 0 < n) (z : Environment) :
    value h t x b n z ≤ b ↔
      ∀ i, between (source h (mesh n) i) (target h (mesh n) t x b) z ≤ duration (mesh n) t := by
  have hp : 0 < 2*(n:ℝ) := by positivity
  simp only [value,Finset.sup'_le_iff,Finset.mem_univ,true_implies,score,add_le_iff_nonpos_right,
    div_le_iff₀ hp,zero_mul,sub_nonpos]

@[fun_prop] theorem continuous_value (n : ℕ) : Continuous (value h t x b n) := by
  unfold value score
  fun_prop

theorem comparable (i : Fin (k+1)) :
    ∀ᶠ n : ℕ in atTop, source h (mesh n) i ≤ target h (mesh n) t x b :=
  eventually_between (p := fun n => source h (mesh n) i)
    (x := fun n => target h (mesh n) t x b) t.property
    (source_space h i) (source_time h i) (target_space h t x b) (target_time h t x b)

theorem moving_score (hg : Joint κ Q γ) (i : Fin (k+1)) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun j => score h t x b (κ j) (w.1 (κ j)) i)
      atTop (𝓝 (h.height i + fieldAt w.2 0 t.val t.property
        (h.time 0 - h.time i) (x + h.time 0))) := by
  have he := moving_between (p := fun n => source h (mesh n) i)
    (x := fun n => target h (mesh n) t x b) hg t.property
    (source_space h i) (source_time h i) (target_space h t x b) (target_time h t x b)
  filter_upwards [he] with w hw
  have hc := ((tendsto_const_nhds (x := b)).sub
    ((cutoff_tendsto h t x b i).comp hg.diverges)).add hw
  rw [sub_sub_cancel] at hc
  refine hc.congr fun j => ?_
  dsimp only [Function.comp_def,score,cutoff,span]
  ring

theorem moving_value (hg : Joint κ Q γ) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun j => value h t x b (κ j) (w.1 (κ j)))
      atTop (𝓝 (output h t x w.2)) := by
  let g (v : Fin (k+1) → ℝ) := Finset.univ.sup' Finset.univ_nonempty v
  have hc : Continuous g := by unfold g; fun_prop
  filter_upwards [ae_all_iff.mpr (moving_score h t x b hg)] with w hw
  exact hc.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hw)

end Peaks

end
end KPZ.Corner
