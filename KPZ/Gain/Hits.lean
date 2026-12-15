module

public import KPZ.Gain.Average

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open scoped BigOperators

variable {I T : Type*} [Fintype T]
  {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  {F : T → (∀ i, X i) → ℝ}

private theorem quadratic_bound {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ r : ℝ, 2*r*u ≤ r^2*v+w) : u^2 ≤ v*w := by
  rcases hv.eq_or_lt with e|e
  · subst v
    by_cases hu : u = 0
    · simp [hu]
    have h' := h ((w+1)/u)
    rw [mul_assoc,div_mul_cancel₀ _ hu] at h'
    linarith only [hw,h']
  have h' := (h (u/v))
  field_simp at h'
  linarith

theorem cost_dual {f : (∀ i, X i) → ℝ} (hm : Measurable f)
    (hf : MemLp f 2 (Measure.infinitePi μ)) (S : Set I) (r : ℝ) :
    2*r*(∫ p, rise f S p ∂double μ) ≤
      r^2*(double μ).real {p | 0 < rise f S p} + ∫ p, rise f S p ^ 2 ∂double μ := by
  let A := {p | 0 < rise f S p}
  have ha : MeasurableSet A :=
    measurableSet_lt measurable_const ((measurable_change hm S).sup measurable_const)
  have hr := rise_square μ hf S
  have hi : Integrable (A.indicator (1 : ((∀ i, X i) × (∀ i, X i)) → ℝ)) (double μ) := (integrable_const _).indicator ha
  rw [← integral_const_mul, ← integral_indicator_one ha, ← integral_const_mul,
    ← integral_add (hi.const_mul (r^2)) hr.integrable_sq]
  apply integral_mono ((hr.integrable one_le_two).const_mul _)
    ((hi.const_mul (r^2)).add hr.integrable_sq)
  intro p
  simp only [Pi.add_apply]
  by_cases hp : p ∈ A
  · rw [Set.indicator_of_mem hp,Pi.one_apply]
    nlinarith only [sq_nonneg (r - rise f S p)]
  · rw [Set.indicator_of_notMem hp,
      le_antisymm (le_of_not_gt (show ¬ 0 < rise f S p from hp)) (le_max_right _ _)]
    simp

theorem first_square (hm : ∀ m, Measurable (F m)) (hf : ∀ m, MemLp (F m) 2 (Measure.infinitePi μ))
    (S : Set I) :
    (∫ p, rise (across F) S p ∂double μ)^2 ≤ chance μ F S 0 * cost μ F S := by
  let u := 𝔼 m, ∫ p, rise (F m) S p ∂double μ
  have hi (m) := (rise_square μ (hf m) S).integrable one_le_two
  have h : (∫ p, rise (across F) S p ∂double μ) ≤ u := by
    have h₁ : Integrable (fun p => 𝔼 m, rise (F m) S p) (double μ) := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (integrable_finsetSum _ fun m _ => hi m).div_const _
    apply le_trans (integral_mono ((rise_square μ (across_square hf) S).integrable one_le_two)
      h₁ (rise_across F S))
    simp only [u, Finset.expect_eq_sum_div_card, integral_div]
    rw [integral_finsetSum _ fun m _ => hi m]
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => le_max_right _ _) h 2).trans
    (quadratic_bound (chance_nonneg μ F S 0) (cost_nonneg μ F S) ?_)
  intro r
  unfold u chance cost
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun m _ => cost_dual μ (hm m) (hf m) S r

end
end KPZ.Gain
