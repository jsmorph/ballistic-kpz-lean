module

public import KPZ.GOE.Identification
public import KPZ.Calibration.Moments

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open RMTFoundations.AiryKernel RMTFoundations.TWLeftTail
noncomputable section

theorem left_bound {x : ℝ} (hx : 1 ≤ x) :
    TW1R (-x) ≤ exp (-signedTraceFloor - x*originMass/8) := by
  refine (TW1R_trace_square_bound_unconditional _).2.trans (exp_le_exp.mpr ?_)
  linarith only [hankelSignedTrace_lower (-x) (by linarith),
    airyTraceIntegral_linear_lower (-x) (by linarith)]

theorem negative_integrable {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ x, ν.real (Iic x) = TW1R x) :
    Integrable (fun x => exp (-(originMass/16)*x)) ν := by
  let q := originMass/16
  have hq : 0 < q := div_pos originMass_pos (by norm_num)
  let f := fun x => exp (-q*x)
  let s := fun n : ℕ => Ioc (-((n:ℝ)+1)) (-(n:ℝ))
  have hb (n : ℕ) (x : ℝ) (hx : x ∈ s n) : ‖f x‖ ≤ exp (q*(n+1)) := by
    unfold f
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hq.le
  have hi (n : ℕ) : IntegrableOn f (s n) ν :=
    IntegrableOn.of_bound (measure_lt_top _ _) (by unfold f; fun_prop) _
      (ae_restrict_of_forall_mem measurableSet_Ioc (hb n))
  have he : Summable (fun n : ℕ => ∫ x in s n, ‖f x‖ ∂ν) := by
    have hg := summable_geometric_of_lt_one (exp_pos (-q)).le (exp_lt_one_iff.mpr (by linarith))
    apply Summable.of_norm_bounded_eventually (hg.mul_left (exp (q-signedTraceFloor)))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hl : ν.real (s n) ≤ exp (-signedTraceFloor - n*originMass/8) := by
      apply (measureReal_mono Ioc_subset_Iic_self).trans
      rw [h]
      exact left_bound (by exact_mod_cast hn)
    have hu := setIntegral_mono_on (hi n).norm (integrableOn_const
      (C := exp (q*(n+1)))) measurableSet_Ioc (hb n)
    rw [setIntegral_const,smul_eq_mul] at hu
    apply hu.trans
    apply (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans
    rw [← exp_nat_mul,← exp_add,← exp_add]
    unfold q
    exact le_of_eq (by congr 1; ring)
  have hpos : IntegrableOn f (Ici 0) ν := by
    apply IntegrableOn.of_bound (measure_lt_top _ _) (by unfold f; fun_prop) 1
    apply ae_restrict_of_forall_mem measurableSet_Ici
    intro x hx
    exact (Real.norm_of_nonneg (exp_pos _).le).le.trans
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hx))
  rw [← integrableOn_univ]
  apply (hpos.union (integrableOn_iUnion_of_summable_integral_norm hi he)).mono_set
  intro x _
  rcases le_or_gt 0 x with hx | hx
  · exact Or.inl hx
  exact Or.inr (mem_iUnion.mpr ⟨⌊-x⌋₊,by
    have := Nat.floor_le (neg_nonneg.mpr hx.le)
    have := Nat.lt_floor_add_one (-x)
    constructor <;> linarith⟩)

theorem moments {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ x, ν.real (Iic x) = TW1R x) (k : ℕ) :
    Integrable (fun x => x^k) ν := by
  have hq : 0 < originMass/16 := div_pos originMass_pos (by norm_num)
  exact integrable_pow_of_integrable_exp_mul (X := id) hq.ne'
    ((right_tail h).integrable_exp hq.le) (negative_integrable h) k

theorem MatrixLimit.nontrivial (h : MatrixLimit) : 0 < lawVariance h.limit :=
  Calibration.variance_positive h.tail (moments h.cdf 2)

end
end KPZ.GOE
