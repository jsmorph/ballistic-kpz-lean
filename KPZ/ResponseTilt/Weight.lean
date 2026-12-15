module

public import KPZ.ResponseTilt.Gain
public import KPZ.ResponseTilt.Derivative

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

def linear (V : ℝ≥0) (r : Slice → ℕ) (w : Heights × Slice) :=
  endpointGap walk (r w.2) w.1 / V

def quadratic (V : ℝ≥0) (r : Slice → ℕ) (w : Heights × Slice) :=
  (r w.2 : ℝ) / V

variable {r : Slice → ℕ}

theorem measurable_linear (V : ℝ≥0) (hr : Measurable r) : Measurable (linear V r) := by
  have h : Measurable (fun y : Heights × ℕ => endpointGap walk y.2 y.1) :=
    measurable_from_prod_countable_left fun i => (endpointGap_law V i).measurable
  exact (h.comp (measurable_fst.prodMk (hr.comp measurable_snd))).div_const _

theorem measurable_quadratic (V : ℝ≥0) (hr : Measurable r) : Measurable (quadratic V r) :=
  ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (hr.comp measurable_snd)).div_const _

theorem coefficients_le (V : ℝ≥0) (r s : Slice → ℕ) (h : r ≤ s) (w : Heights × Slice) :
    |linear V r w| + |quadratic V r w| ≤ envelope s w / V := by
  have hi : (r w.2:ℤ) ∈ window 0 (s w.2) := mem_window.mpr (by simpa using h w.2)
  have hj : -(r w.2:ℤ) ∈ window 0 (s w.2) := mem_window.mpr (by simpa using h w.2)
  simp only [linear,quadratic,abs_div,abs_of_nonneg V.coe_nonneg,← add_div,
    Nat.abs_cast,endpointGap,Pi.sub_apply,envelope]
  apply div_le_div_of_nonneg_right _ V.coe_nonneg
  have hn := (abs_sub _ _).trans (add_le_add (le_windowSup walk hi w.1)
    (le_windowSup walk hj w.1))
  rw [two_mul]
  exact add_le_add hn (Nat.cast_le.mpr (h w.2))

theorem Radius.weight (hr : Radius t r) (V : ℝ≥0) (u : ℝ) (hu : 0 ≤ u) :
    Integrable (fun w => Real.exp (u*(|linear V r w|+|quadratic V r w|))) (sampleLaw V t) := by
  have hl := measurable_linear V hr.measurable
  have hq := measurable_quadratic V hr.measurable
  apply (hr.exp_envelope V (div_nonneg hu V.coe_nonneg)).mono' (by fun_prop)
  filter_upwards with w
  rw [norm_of_nonneg (exp_pos _).le,div_mul_eq_mul_div,mul_div_assoc]
  exact exp_monotone (mul_le_mul_of_nonneg_left (coefficients_le V r r le_rfl w) hu)

end
end KPZ.ResponseTilt
