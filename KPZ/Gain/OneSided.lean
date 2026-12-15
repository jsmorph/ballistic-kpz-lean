module

public import KPZ.Gain.Replacement

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {F : (∀ i, X i) → ℝ}

abbrev rise (F : (∀ i, X i) → ℝ) (s : Set I) (p : (∀ i, X i) × (∀ i, X i)) :=
  max (change F s p) 0

theorem change_split (hm : Measurable F) (s : Set I)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hi : Integrable (fun p => φ (change F s p)) (double μ)) :
    (∫ p, φ (change F s p) + φ (-change F s p) ∂double μ) =
      2 * ∫ p, φ (change F s p) ∂double μ := by
  have hs := swap_law μ s
  have h : Integrable (fun p => φ (-change F s p)) (double μ) := by
    simpa only [Function.comp_def, change_swap] using hs.integrable_comp_of_integrable hi
  have he := integral_preserving hs (hφ.comp (measurable_change hm s))
  simp only [Function.comp_apply, change_swap] at he
  rw [integral_add hi h, he, two_mul]

theorem abs_change (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    (∫ p, |change F s p| ∂double μ) = 2 * ∫ p, rise F s p ∂double μ := by
  have h := change_split hm s (φ := fun z => max z 0)
    (measurable_id.max measurable_const) ((change_memLp hf s).pos_part.integrable one_le_two)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only
  rcases le_total 0 (change F s p) with hp|hp
  · rw [abs_of_nonneg hp, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), add_zero]
  rw [abs_of_nonpos hp, max_eq_right hp, max_eq_left (neg_nonneg.mpr hp), zero_add]

theorem loss_rise (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    loss μ F s = ∫ p, rise F s p ^ 2 ∂double μ := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← loss_change hm hf]
  have h := change_split hm s (φ := fun z => (max z 0)^2)
    ((measurable_id.max measurable_const).pow_const _) (change_memLp hf s).pos_part.integrable_sq
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only
  rcases le_total 0 (change F s p) with hp|hp
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    ring
  rw [max_eq_right hp, max_eq_left (neg_nonneg.mpr hp)]
  ring

end
end KPZ.Gain
