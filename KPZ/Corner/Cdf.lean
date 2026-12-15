module

public import KPZ.Corner.Packed
public import KPZ.Corner.Passage
public import KPZ.Corner.Scaling
public import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Reference KPZDirectedLandscape KPZDirectedLandscape.TASEP KPZDirectedLandscape.KPZFixedPoint

def centered (t : Positive) (x b : ℝ) (n : ℕ) (z : Environment) : ℝ :=
  let m := idxM (mesh n) t x b
  let k := idxK (mesh n) t x b
  (passage m k z - 2*((m:ℝ)+k))/(2*(n:ℝ))

def threshold (t : Positive) (x b : ℝ) (n : ℕ) : ℝ :=
  (duration (mesh n) t -
    2*((idxM (mesh n) t x b:ℝ)+idxK (mesh n) t x b))/(2*(n:ℝ))

@[fun_prop] theorem continuous_centered (t : Positive) (x b : ℝ) (n : ℕ) :
    Continuous (centered t x b n) := by
  unfold centered
  fun_prop

variable {r : ℕ} (t : Positive) (ξ : Fin r → ℝ) (hξ : StrictMono ξ) (b : Fin r → ℝ)

include hξ in
theorem packed_event :
    ∀ᶠ n in atTop, packedCdf packed (mesh n) t ξ b =
      field.real {z | ∀ i, centered t (ξ i) (b i) n z ≤ threshold t (ξ i) (b i) n} := by
  have hl := mesh_tendsto.eventually (packed_labels_eventually packed t ξ b hξ.injective)
  filter_upwards [hl,eventually_all.mpr (fun i => eventually_indices t (ξ i) (b i)),
      eventually_gt_atTop 0] with n h hn hp
  obtain ⟨labels,hl⟩ := h
  have he (i) : observationLabel packed (mesh n) t (ξ i) (b i) ≤ (width (mesh n) : ℤ) := by
    rw [← hl i]
    exact_mod_cast (labels i).isLt
  have hk (i) : idxK (mesh n) t (ξ i) (b i) < width (mesh n) := by
    have h₁ := he i
    have h₂ := (hn i).1
    unfold idxK
    omega
  have he₀ : 0 ≤ 2*t.val/((mesh n).val * Real.sqrt (mesh n).val) :=
    div_nonneg (mul_nonneg (by norm_num) t.property.le)
      (mul_nonneg (mesh n).property.le (Real.sqrt_nonneg _))
  rw [packed_rectangle _ _ _ _ (fun i => ⟨(hn i).1,he i,(hn i).2⟩),
    particle_passage (width_pos _) _ (start_val _) _ _ hk he₀]
  have hpos : 0 < 2*(n:ℝ) := by positivity
  simp only [centered,threshold,div_le_div_iff_of_pos_right hpos,sub_le_sub_iff_right,duration]

theorem cdf :
    Tendsto (fun n => field.real {z | ∀ i, centered t (ξ i) (b i) n z ≤
      threshold t (ξ i) (b i) n}) atTop (𝓝 (mqrCdf (singleWedge 0 0) t ξ hξ b)) := by
  have h := (tendsto_packedCdf_mqrCdf (singleWedge 0 0) t ξ hξ b).comp mesh_tendsto
  have he : (singleWedge 0 0).sites.max' (singleWedge 0 0).nonempty = 0 := by
    simp [singleWedge]
  simp only [Function.comp_def,he,sub_zero] at h
  exact h.congr' (packed_event t ξ hξ b)

end
end KPZ.Corner
