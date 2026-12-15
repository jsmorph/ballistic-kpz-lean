module

public import KPZ.ResponseTilt.Covariance

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

private theorem quadratic_bound {a b M : ℝ} (h : |a|+|b| ≤ M/V) (hM : 0 ≤ M) :
    |a^2 - 2*b| ≤ (2/(V:ℝ)^2 + 2/V) * exp M := by
  have ha := (le_add_of_nonneg_right (abs_nonneg _)).trans h
  have hb := (le_add_of_nonneg_left (abs_nonneg _)).trans h
  have he := pow_div_factorial_le_exp M hM 2
  norm_num at he
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg a),abs_mul,abs_of_pos zero_lt_two,add_mul]
  apply add_le_add
  · rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans
    (div_le_div_of_nonneg_right (by linarith [add_one_le_exp M]) V.coe_nonneg)) zero_le_two

theorem clipped_limit (V t : ℝ≥0) :
    Tendsto (fun R : ℕ => ∫ w, term V t (fun ω => min R (reach ω)) w ∂sampleLaw V t)
      atTop (𝓝 (∫ w, term V t reach w ∂sampleLaw V t)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun w => |gain walk t 0 w| * ((2/(V:ℝ)^2 + 2/V) * exp (envelope reach w)))
  · intro R
    have hr := radius_min t R
    exact (derivative_integrable (gain_two V t) (measurable_linear V hr.measurable)
      (measurable_quadratic V hr.measurable) (hr.weight V)).aestronglyMeasurable
  · exact (gain_two V t).abs.integrable_mul ((exp_two V t).const_mul _)
  · intro R
    filter_upwards with w
    rw [term,norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (quadratic_bound (coefficients_le V _ reach (fun _ => min_le_right _ _) w)
        (envelope_nonneg reach w)) (abs_nonneg _)
  filter_upwards with w
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (reach w.2)] with R hR
  simp only [term,linear,quadratic,min_eq_right hR]

end
end KPZ.ResponseTilt
