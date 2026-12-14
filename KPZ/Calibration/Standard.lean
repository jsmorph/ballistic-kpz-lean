module

public import KPZ.Calibration.Moments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

def sigma (t : ℝ≥0) := √(heightVariance t)

structure StandardLaw (ν : ProbabilityMeasure ℝ) : Prop where
  limit : FlatLimit sigma (1 / √(lawVariance ν)) ν
  regular : ∀ u : ℝ≥0, 0 < u →
    Tendsto (fun t => sigma (u*t) / sigma t) atTop (𝓝 (cubeScale u))

variable {ν : ProbabilityMeasure ℝ}

private def aboveOne : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min 1 (max 0 (x-1)),by fun_prop⟩ 1
    (by
      intro x y
      rw [Real.dist_eq]
      let f (x : ℝ) := min 1 (max 0 (x-1))
      have h0 (x) : 0 ≤ f x := by unfold f; positivity
      have h1 (x) : f x ≤ 1 := min_le_left _ _
      change |f x - f y| ≤ 1
      apply abs_sub_le_iff.mpr
      constructor <;> linarith [h0 x,h0 y,h1 x,h1 y])

private theorem aboveOne_nonneg (x : ℝ) : 0 ≤ aboveOne x :=
  le_min zero_le_one (le_max_left _ _)

private theorem aboveOne_pos (hν : GOERightTail (ν : Measure ℝ)) {c : ℝ} (hc : 0 < c) :
    0 < ∫ x, aboveOne (c*x) ∂(ν : Measure ℝ) := by
  have hi : Integrable (fun x => aboveOne (c*x)) (ν : Measure ℝ) := by
    apply Integrable.of_bound (by fun_prop) ‖aboveOne‖
    exact Eventually.of_forall fun x => aboveOne.norm_coe_le_norm _
  apply (integral_pos_iff_support_of_nonneg (fun x => aboveOne_nonneg _) hi).mpr
  obtain ⟨a,ha,hl⟩ := ((eventually_gt_atTop (1/c)).and
    ((tendsto_order.mp hν).2 0 (by norm_num))).exists
  have hp : (ν : Measure ℝ) (Set.Ioi a) ≠ 0 := by
    intro h
    have h0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h
    simp [h0] at hl
  apply measure_pos_of_superset _ hp
  intro x hx
  have h : 1 < c*x := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp (ha.trans hx)
  change min 1 (max 0 (c*x-1)) ≠ 0
  exact (lt_min zero_lt_one ((sub_pos.mpr h).trans_le (le_max_right _ _))).ne'

theorem StandardLaw.sigma_pos (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ)) :
    ∀ᶠ t in atTop, 0 < sigma t := by
  have hv := variance_positive hν (h.limit.finite 2)
  have hv' : 0 < (1 / √(lawVariance ν))^2 * lawVariance ν := by positivity
  filter_upwards [h.limit.variance_expansion.eventually (lt_mem_nhds hv')] with t ht
  exact (sqrt_nonneg _).lt_of_ne fun he => by simp [← show 0 = sigma t from he] at ht

private theorem scaledHeight_one (n : ℝ≥0) : scaledHeight 1 n = fluctuation beta n := by
  funext ω
  simp [scaledHeight,fluctuation]

private theorem tilted_one :
    ∀ᶠ t in atTop, (∫ ω, exp (fluctuation beta t ω) ∂clocks t) ≤ exp 1 := by
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h := scaledHeight_exp 1 1 t
  simp only [one_mul,scaledHeight_one] at h
  rw [h]
  apply le_trans (centeredMGF_le (one_div_pos.mpr (beta_pos t)).le ht)
  rw [mul_comm]
  exact exp_monotone (normalizedPressure_le ht)

theorem StandardLaw.bounded_ratio_of_tail (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ)) :
    ∃ C : ℝ, ∀ᶠ t in atTop, sigma t / beta t ∈ Set.Icc 0 C := by
  let c := 1 / √(lawVariance ν)
  let p := (∫ x, aboveOne (c*x) ∂(ν : Measure ℝ)) / 2
  have hc := one_div_pos.mpr (sqrt_pos.mpr (variance_positive hν (h.limit.finite 2)))
  have hpos := aboveOne_pos hν hc
  have hp : 0 < p := half_pos hpos
  have hw := h.limit.distribution
  have hl := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hw.forall_aemeasurable hw.aemeasurable_limit).mp hw aboveOne
  refine ⟨log (exp 1 / p),?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hpos)),tilted_one,
    h.sigma_pos hν] with t ht hle hs
  have hb := beta_pos t
  refine ⟨(div_pos hs hb).le,(le_log_iff_exp_le (div_pos (exp_pos _) hp)).mpr ?_⟩
  rw [le_div_iff₀ hp]
  apply le_trans (mul_le_mul_of_nonneg_left ht.le (exp_pos _).le)
  rw [← integral_const_mul]
  apply le_trans _ hle
  have hi := scaledHeight_exp_integrable zero_le_one 1 t
  simp only [scaledHeight_one,one_mul] at hi
  apply integral_mono_of_nonneg (Eventually.of_forall fun ω =>
    mul_nonneg (exp_pos _).le (aboveOne_nonneg _)) hi
  refine Eventually.of_forall fun ω => ?_
  change exp (sigma t / beta t) * min 1 (max 0 (fluctuation sigma t ω - 1)) ≤ _
  rcases le_or_gt (fluctuation sigma t ω) 1 with hx|hx
  · rw [max_eq_left (sub_nonpos.mpr hx),min_eq_right zero_le_one,mul_zero]
    exact (exp_pos _).le
  apply le_trans (mul_le_of_le_one_right (exp_pos _).le (min_le_left _ _))
  apply exp_monotone
  apply div_le_div_of_nonneg_right _ hb.le
  exact ((one_lt_div hs).mp hx).le

theorem StandardLaw.bounded_ratio (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (_hg : BetaGrowth) :
    ∃ C : ℝ, ∀ᶠ t in atTop, sigma t / beta t ∈ Set.Icc 0 C := by
  exact h.bounded_ratio_of_tail hν

theorem StandardLaw.slab {n : ℕ → ℝ≥0} (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hn : Tendsto n atTop atTop) {r : ℝ}
    (hr : Tendsto (fun i => sigma (n i) / beta (n i)) atTop (𝓝 r)) :
    SlabLimit (ν : Measure ℝ) n (r * (1 / √(lawVariance ν))) := by
  intro T hT
  let c := 1 / √(lawVariance ν)
  have hs := h.sigma_pos hν
  have hTn := hn.const_mul_atTop hT
  have hscale : Tendsto (fun i => sigma (T*n i) / beta (n i)) atTop (𝓝 (r * cubeScale T)) := by
    refine (hr.mul ((h.regular T hT).comp hn)).congr' ?_
    filter_upwards [hn.eventually hs] with i hi
    simp only [Function.comp_apply]
    field_simp
  have hw : Tendsto (fun t => (clocks t).toProbabilityMeasure.map (fluctuation sigma t))
      atTop (𝓝 (ν.map (fun x => c*x))) := h.limit.distribution.tendsto
  have hm := (multiplyLaw_continuous.tendsto _).comp
    ((hw.comp hTn).prodMk_nhds hscale)
  simp only [Function.comp_def,multiplyLaw_map _ _ (measurable_fluctuation _ _),
    multiplyLaw_map _ (fun x => c*x) (by fun_prop),← mul_assoc] at hm
  rw [mul_right_comm r (cubeScale T) c] at hm
  refine ⟨fun i => by unfold scaledHeight; fun_prop,by fun_prop,hm.congr' ?_⟩
  filter_upwards [hTn.eventually hs] with i hi
  have he : scaledHeight T (n i) =
      fun ω => sigma (T*n i)/beta (n i) * fluctuation sigma (T*n i) ω := by
    funext ω
    unfold scaledHeight fluctuation
    rw [div_mul_div_comm,mul_comm (sigma (T*n i)),mul_div_mul_right _ _ hi.ne']
  rw [he]
  rfl

theorem SlabLimit.nonzero {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ → ℝ≥0} {a : ℝ}
    (h : SlabLimit μ n a) (hn : Tendsto n atTop atTop)
    (hg : BetaGrowth) (hf : FinitePressure) (hμ : GOERightTail μ) : a ≠ 0 := by
  rintro rfl
  obtain ⟨C,_,he⟩ := hf 1 one_pos
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop 2).and
    ((error_limit C).eventually (gt_mem_nhds zero_lt_one))).exists
  have hp : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hq := hg.log_mgf_limit hμ hp (show 0 ≤ 0*cubeScale T by simp) zero_le_one hn (h T hp)
  simp only [zero_mul,one_mul,exp_zero,integral_const,probReal_univ,one_smul,log_one] at hq
  have hle : (T : ℝ) - C * log (2*T) ≤ 0 := by
    apply ge_of_tendsto hq
    filter_upwards [hn.eventually he,hn.eventually hg.normalized] with i hi hu
    have hi' := hi T hT
    rw [hu,mul_one] at hi'
    linarith
  rw [div_lt_one (NNReal.coe_pos.mpr hp)] at ht
  linarith

theorem StandardLaw.deviation_limit (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) :
    Tendsto (fun t => sigma t / beta t) atTop (𝓝 (cubeScale 3 * √(lawVariance ν))) := by
  have hv := sqrt_pos.mpr (variance_positive hν (h.limit.finite 2))
  obtain ⟨C,hC⟩ := h.bounded_ratio hν hg
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨r,hr,m,hm,hl⟩ := isCompact_Icc.tendsto_subseq' (hn.eventually hC).frequently
  have ht := hn.comp hm.tendsto_atTop
  have hs := h.slab hν ht hl
  have ha := (mul_nonneg hr.1 (one_div_pos.mpr hv).le).lt_of_ne (hs.nonzero ht hg hf hν).symm
  have he := hs.coefficient ha ht hg hf hν
  rw [← mul_div_assoc,mul_one,div_eq_iff hv.ne'] at he
  rw [← he]
  exact ⟨m,hl⟩

theorem StandardLaw.subsequences (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) : SubsequenceLimits (ν : Measure ℝ) := by
  intro n hn
  have hv := sqrt_pos.mpr (variance_positive hν (h.limit.finite 2))
  have hp := cubeScale_pos (by norm_num : (0 : ℝ≥0) < 3)
  exact ⟨id,strictMono_id,_,mul_pos (mul_pos hp hv) (one_div_pos.mpr hv),
    h.slab hν hn ((h.deviation_limit hν hg hf).comp hn)⟩

theorem StandardLaw.intrinsic_limit (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) : FlatLimit (intrinsic beta) 1 ν := by
  have hp := cubeScale_pos (by norm_num : (0 : ℝ≥0) < 3)
  have hv := sqrt_pos.mpr (variance_positive hν (h.limit.finite 2))
  have ht : Tendsto (fun t => sigma t / intrinsic beta t) atTop (𝓝 (√(lawVariance ν))) := by
    have hl := (h.deviation_limit hν hg hf).div_const (cubeScale 3)
    rw [mul_div_cancel_left₀ _ hp.ne'] at hl
    exact hl.congr fun t => by rw [div_div,mul_comm (beta t),intrinsic]
  have hl := h.limit.rescale ((h.sigma_pos hν).mono fun _ ht => ht.ne') ht
  rwa [mul_div_cancel₀ _ hv.ne'] at hl

end Calibration

end
end KPZ
