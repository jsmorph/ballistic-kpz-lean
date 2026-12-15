module

public import KPZ.HeightMoments.Joint

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration ProbabilityTheory Real

private theorem power_bound {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (k : ℕ) (x : ℝ) :
    |x|^k ≤ (k.factorial:ℝ)/c^k*b^k * exp (c/b*|x|) := by
  have h := pow_div_factorial_le_exp (c/b*|x|) (by positivity) k
  rw [mul_pow,div_pow] at h
  field_simp at h ⊢
  exact h

theorem absolute_moments (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
      Integrable (fun ω => |X ω-speed*t|^k) (clocks t) ∧
      (∫ ω, |X ω-speed*t|^k ∂clocks t) ≤ C*beta t^k := by
  obtain ⟨c,C,hc,hC,h⟩ := marginal_exponential
  refine ⟨(k.factorial:ℝ)/c^k*C,by positivity,fun t ht X hX => ?_⟩
  obtain ⟨hi,hj⟩ := h t ht X hX
  let A := (k.factorial:ℝ)/c^k*beta t^k
  have hp (ω : Slice) : |X ω-speed*t|^k ≤ A*exp (c/beta t*|X ω-speed*t|) :=
    power_bound hc (beta_pos t) _ _
  have hk : Integrable (fun ω => |X ω-speed*t|^k) (clocks t) := by
    have := hX.measurable
    apply (hi.const_mul A).mono' (by fun_prop)
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp ω
  refine ⟨hk,(integral_mono hk (hi.const_mul A) hp).trans ?_⟩
  rw [integral_const_mul]
  have hb := beta_pos t
  exact (mul_le_mul_of_nonneg_left hj (show 0 ≤ A by unfold A; positivity)).trans_eq
    (by unfold A;ring)

theorem mean_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
      speed*t - (∫ ω, X ω ∂clocks t) ≤ C*beta t := by
  obtain ⟨C,hC,h⟩ := absolute_moments 1
  refine ⟨C,hC,fun t ht X hX => ?_⟩
  obtain ⟨hi,hj⟩ := h t ht X hX
  simp only [pow_one] at hi hj
  have hp (ω : Slice) : speed*t-X ω ≤ |X ω-speed*t| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have hk := (integral_mono ((integrable_const _).sub (hX.integrable t)) hi hp).trans hj
  simpa [integral_sub (integrable_const _) (hX.integrable t)] using hk

theorem variance_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
      variance X (clocks t) ≤ C*beta t^2 := by
  obtain ⟨C,hC,h⟩ := absolute_moments 2
  refine ⟨C,hC,fun t ht X hX => ?_⟩
  have hm := hX.measurable.aestronglyMeasurable (μ := clocks t)
  rw [← variance_sub_const hm (speed*t)]
  apply (variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)).trans
  simpa only [sq_abs,Pi.pow_apply,Pi.sub_apply] using (h t ht X hX).2

end
end KPZ.HeightMoments
