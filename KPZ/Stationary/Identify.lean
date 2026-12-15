module

public import KPZ.Stationary.Bounds
public import KPZ.Profiles.Cdf

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

variable {m : ℕ}

theorem tighten (ξ b : Fin m → ℝ) (h : ∀ δ : ℝ, 0 < δ →
    (ν : Measure Line) (box ξ b) ≤ (ρ : Measure Line) (box ξ (fun i => b i+δ*|ξ i|))) :
    (ν : Measure Line) (box ξ b) ≤ (ρ : Measure Line) (box ξ b) := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  let B (n : ℕ) := box ξ (fun i => b i+r n*|ξ i|)
  have ha : Antitone B := by
    intro n l hnl f hf i
    exact (hf i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) (abs_nonneg _)))
  have ht := tendsto_measure_iInter_atTop (μ := (ρ : Measure Line))
    (fun _ => (measurable_box _ _).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  apply le_trans (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall (fun n => h (r n) (by unfold r;positivity))))
  apply measure_mono
  intro f hf i
  have h₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ := (h₀.mul_const |ξ i|).const_add (b i)
  rw [zero_mul,add_zero] at h₁
  exact ge_of_tendsto h₁ (Eventually.of_forall (fun n => mem_iInter.mp hf n i))

theorem identify (h : ∀ {m : ℕ} (ξ b : Fin m → ℝ),
    (ν : Measure Line) (box ξ b) = (ρ : Measure Line) (box ξ b)) : ν = ρ := by
  apply cdf_ext
  intro m ξ _ b
  let X := fun (f : Line) i => aligned (ξ i) (f (ξ i))
  have hm : Measurable X := by
    apply Measurable.of_eval
    intro i
    unfold X aligned
    split
    · exact (ContinuousMap.measurable_eval _).neg
    · exact ContinuousMap.measurable_eval _
  have he : (ν : Measure Line).map X = (ρ : Measure Line).map X := by
    apply Brownian.boxes_ext
    intro v
    rw [Measure.map_apply hm measurableSet_Iic,Measure.map_apply hm measurableSet_Iic]
    exact h ξ v
  let S := {v : Fin m → ℝ | ∀ i, aligned (ξ i) (v i) ≤ b i}
  have hs : MeasurableSet S := by
    have hh : Measurable (fun (v : Fin m → ℝ) i => aligned (ξ i) (v i)) := by
      apply Measurable.of_eval
      intro i
      unfold aligned
      split <;> fun_prop
    exact hh (measurableSet_Iic (a := b))
  have hi : X ⁻¹' S = {f : Line | ∀ i, f (ξ i) ≤ b i} := by
    ext f
    simp only [S,X,mem_preimage,mem_ofPred_eq]
    apply forall_congr'
    intro i
    unfold aligned
    split <;> simp
  rw [← hi,Measure.real_def,Measure.real_def,← Measure.map_apply hm hs,
    ← Measure.map_apply hm hs,he]

theorem invariant_unique (hn : Normalized σ Q) (hs : Flat.Growth σ) (hr : Flat.Growth ρ)
    (hi : Invariant ρ Q p) : ρ = σ := by
  apply identify
  intro m ξ b
  apply le_antisymm
  · apply tighten
    intro δ hδ
    have he := bound hn (show p-δ < p by linarith) hs hr
      (fun τ => hn.stationary τ _) hi ξ b
    simpa only [sub_sub_cancel] using he
  · apply tighten
    intro δ hδ
    have he := bound hn (show p < p+δ by linarith) hr hs
      hi (fun τ => hn.stationary τ _) ξ b
    simpa only [add_sub_cancel_left] using he

end
end KPZ.Stationary
