module

public import KPZ.Gain.ShiftCost

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
open scoped NNReal BigOperators
open Calibration Fields Intervals Comparison.Endpoint

variable {s t : ℝ≥0} {x y : ℤ} {M n i : ℕ} {A r C p : ℝ}

theorem negative_average (hM : 0 < M) (hA : 0 < A)
    (h : M * A ≤ beta t / beta s) {ω : Slice}
    (hx : speed * t + 2 * beta t ≤ score0 0 0 ω)
    (hy : ¬ ∃ i : Fin M, translated s t i ω + A < translated s t (i.val+1) ω) :
    spatialAverage s t M ω ≤ -(beta t / beta s) := by
  push Not at hy
  have h₀ : translated s t 0 ω ≤ -2*(beta t / beta s) := by
    rw [translated, column_zero, Q0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hx]) (beta_pos s).le
  have h₁ (i : ℕ) (hi : i ≤ M) :
      translated s t i ω ≤ -2*(beta t / beta s) + i*A := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      refine (hy ⟨i,hi⟩).trans ?_
      push_cast
      linarith only [ih (by omega)]
  unfold spatialAverage
  refine Finset.expect_le ⟨⟨0,hM⟩,Finset.mem_univ _⟩ fun i _ => ?_
  have hi := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr i.isLt.le) hA.le).trans h
  linarith only [h₁ i i.isLt.le,hi]

theorem negative_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → ∃ L : ℝ, 0 < L ∧ ∀ s t : ℝ≥0,
      1 ≤ s → 1 ≤ t → L ≤ beta t / beta s →
      c ≤ (clocks t).real {ω | spatialAverage s t M ω ≤ -(beta t / beta s)} := by
  obtain ⟨c,hc,h⟩ := HeightMoments.saving (by norm_num : (0:ℝ) < 2)
  refine ⟨c/2,half_pos hc,fun M hM => ?_⟩
  obtain ⟨A,hA,ha⟩ := shifted_rare (half_pos hc) M
  refine ⟨M*A,by positivity,fun s t hs ht hL => ?_⟩
  let E := {ω | ∃ i : Fin M, translated s t i ω + A < translated s t (i.val+1) ω}
  let U := {ω | spatialAverage s t M ω ≤ -(beta t / beta s)}
  have he : {ω | speed*t + 2*beta t ≤ score0 0 0 ω} ⊆ E ∪ U := by
    intro ω hx
    exact or_iff_not_imp_left.mpr (negative_average hM hA hL hx)
  have h' := (h t ht).trans ((measureReal_mono he (measure_ne_top _ _)).trans
    (measureReal_union_le E U))
  have he' : (clocks t).real E ≤ c/2 := ha s t hs (zero_lt_one.trans_le ht)
  change c/2 ≤ (clocks t).real U
  linarith only [h',he']

theorem variance_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → ∃ L : ℝ, 0 < L ∧ ∀ s t : ℝ≥0,
      1 ≤ s → 1 ≤ t → L ≤ beta t / beta s →
      c * (beta t / beta s) ^ 2 ≤ variance (spatialAverage s t M) (clocks t) := by
  obtain ⟨c,hc,h⟩ := negative_mass
  refine ⟨c,hc,fun M hM => ?_⟩
  obtain ⟨L,hL,h⟩ := h M hM
  refine ⟨L,hL,fun s t hs ht hb => ?_⟩
  let m := ∫ ω, spatialAverage s t M ω ∂clocks t
  have hm : 0 ≤ m := spatialAverage_mean s t M
  have hi : Integrable (fun ω => (spatialAverage s t M ω - m)^2) (clocks t) :=
    ((spatialAverage_square s t M).sub (memLp_const m)).integrable_sq
  rw [variance_eq_integral (measurable_spatialAverage _ _ _).aemeasurable, mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => sq_nonneg _) hi ((beta t/beta s)^2))
  refine mul_le_mul_of_nonneg_left ((h s t hs ht hb).trans
    (measureReal_mono ?_ (measure_ne_top _ _))) (sq_nonneg _)
  intro ω hω
  change spatialAverage s t M ω ≤ -(beta t / beta s) at hω
  change _ ≤ (spatialAverage s t M ω - m)^2
  rw [← neg_sq (spatialAverage s t M ω - m)]
  exact pow_le_pow_left₀ (hL.le.trans hb) (by linarith only [hω,hm]) 2

end
end KPZ.Gain
