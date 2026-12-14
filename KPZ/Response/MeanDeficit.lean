module

public import KPZ.Calibration.Standard

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {ν : ProbabilityMeasure ℝ}

private theorem goe_cubic (hs : SubsequenceLimits (ν : Measure ℝ))
    (hν : GOERightTail (ν : Measure ℝ)) (hg : BetaGrowth) (hf : FinitePressure)
    {q : ℝ} (hq : 0 < q) : (∫ x, exp (q*x) ∂(ν : Measure ℝ)) ≤ exp (q^3/3) := by
  obtain ⟨m,hm,a,ha,hw⟩ := hs _ (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp hm.tendsto_atTop
  have hz := div_pos hq ha
  have hl := hg.log_mgf_limit hν one_pos (mul_pos ha (cubeScale_pos one_pos)).le
    hz.le hn (hw _ one_pos)
  have hu := hw.pressure ha hn hg hf hν hz
  rw [show cubeScale 1 = 1 by simp [cubeScale],mul_one,div_mul_cancel₀ _ ha.ne'] at hl
  rw [div_mul_cancel₀ _ ha.ne'] at hu
  apply (log_le_iff_le_exp (hν.mgf_pos hq.le)).mp
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simpa using slabLogMGF_le hz.le one_pos hi

theorem moment_one_neg (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) : moment ν 1 < 0 := by
  obtain ⟨a,ha,hl⟩ := ((eventually_gt_atTop 1).and
    ((tendsto_order.mp hν).2 0 (by norm_num))).exists
  let p := (ν : Measure ℝ).real (Set.Ioi a)
  have hp : 0 < p := lt_of_le_of_ne measureReal_nonneg fun he => by
    unfold p at he
    simp [← he] at hl
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min zero_lt_one (half_pos hp))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  let z := q^2/2
  have hi : Integrable (fun x : ℝ => x) (ν : Measure ℝ) := by simpa using h.limit.finite 1
  have hqI := hi.const_mul q
  have h₁I : Integrable (fun x => 1+q*x) (ν : Measure ℝ) := (integrable_const _).add hqI
  have hzI := (integrable_const (μ := (ν : Measure ℝ)) z).indicator
    (measurableSet_Ioi (a := a))
  have hx : (∫ x, 1 + q*x + (Set.Ioi a).indicator (fun _ => z) x ∂(ν : Measure ℝ)) ≤
      exp (q^3/3) := by
    apply le_trans _ (goe_cubic (h.subsequences hν hg hf) hν hg hf hq)
    apply integral_mono (h₁I.add hzI) (hν.integrable_exp hq.le)
    intro x
    simp only [Pi.add_apply]
    by_cases hax : x ∈ Set.Ioi a
    · rw [Set.indicator_of_mem hax]
      have hle := le_mul_of_one_le_right hq.le (ha.trans hax).le
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hq.le hle 2) (by norm_num)) |>.trans
          (quadratic_le_exp_of_nonneg (hq.le.trans hle))
    rw [Set.indicator_of_notMem hax,add_zero,add_comm]
    exact add_one_le_exp _
  rw [integral_add h₁I hzI,integral_add (integrable_const _) hqI,
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_indicator measurableSet_Ioi,
    setIntegral_const,smul_eq_mul] at hx
  have hq3 := pow_le_one₀ hq.le h₁.le (n := 3)
  have hq0 : 0 ≤ q^3/3 := by positivity
  have hu := abs_exp_sub_one_le (show |q^3/3| ≤ 1 by rw [abs_of_nonneg hq0]; linarith)
  rw [abs_of_nonneg hq0] at hu
  simp only [moment,pow_one]
  by_contra! hneg
  change 1 + q*(∫ x, x ∂(ν : Measure ℝ)) + p*(q^2/2) ≤ _ at hx
  linarith [mul_nonneg hq.le hneg,(abs_le.mp hu).2,
    mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hq)]

theorem flat_mean_limit (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) :
    ∃ L : ℝ, L < 0 ∧ Tendsto (fun n : ℕ => (mean n - speed*n) / beta n) atTop (𝓝 L) := by
  have ha := cubeScale_pos (by norm_num : (0:ℝ≥0) < 3)
  have hlim := (h.intrinsic_limit hν hg hf).mean_expansion
  rw [one_mul] at hlim
  refine ⟨_,mul_neg_of_pos_of_neg ha (moment_one_neg h hν hg hf),?_⟩
  refine ((hlim.const_mul _).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).congr fun n => ?_
  simp only [Function.comp_apply,intrinsic,NNReal.coe_natCast]
  rw [← div_div,mul_div_assoc',mul_div_cancel₀ _ ha.ne']

end Response

end
end KPZ
