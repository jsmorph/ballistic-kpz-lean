module

public import KPZ.Calibration.Identification
public import KPZ.FixedCoefficient

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open ProbabilityTheory

def CenteredTail : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop,
    (∫ ω, exp (c / beta t * |(seed 0 ω : ℝ) - speed * t|) ∂clocks t) ≤ C

theorem fluctuation_exp (c : ℝ) (t : ℝ≥0) :
    (∫ ω, exp (c * |fluctuation beta t ω|) ∂clocks t) =
      ∫ ω, exp (c / beta t * |(seed 0 ω : ℝ) - speed * t|) ∂clocks t := by
  simp only [fluctuation,height_reversal,abs_div,abs_of_pos (beta_pos t),
    div_mul_eq_mul_div,mul_div_assoc,Function.comp_apply]
  exact integral_preserving (reverse_clocks _)
    (f := fun ω => exp (c * (|(seed 0 ω : ℝ) - speed * t| / beta t))) (by fun_prop)

theorem fluctuation_exp_integrable {c : ℝ} (hc : 0 ≤ c) (t : ℝ≥0) :
    Integrable (fun ω => exp (c * |fluctuation beta t ω|)) (clocks t) := by
  have hp := beta_pos t
  have hi := (reverse_clocks t).integrable_comp_of_integrable
    (seed_exp_integrable t 0 (div_nonneg hc hp.le))
  apply (hi.mul_const (exp (c / beta t * (speed*t)))).mono' (by fun_prop)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le,fluctuation,height_reversal,abs_div,abs_of_pos hp]
  simp only [Function.comp_apply,← exp_add,← mul_add]
  rw [exp_le_exp,div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply div_le_div_of_nonneg_right _ hp.le
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [mul_nonneg speed_pos.le t.coe_nonneg,
    Nat.cast_nonneg (α := ℝ) (seed 0 (reverse ω))]

private theorem power_le_exp {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    (x^k)^2 ≤ ((k*2).factorial : ℝ) / c^(k*2) * exp (c*|x|) := by
  have h := pow_div_factorial_le_exp (c*|x|) (by positivity) (k*2)
  rw [mul_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k*2).factorial)] at h
  rw [pow_mul |x|,← abs_pow,sq_abs] at h
  linarith

theorem CenteredTail.even_bound (h : CenteredTail) (k : ℕ) :
    ∃ B : ℝ, ∀ᶠ t in atTop,
      Integrable (fun ω => (fluctuation beta t ω ^ k)^2) (clocks t) ∧
      (∫ ω, (fluctuation beta t ω ^ k)^2 ∂clocks t) ≤ B := by
  obtain ⟨c,C,hc,hC⟩ := h
  let b := ((k*2).factorial : ℝ) / c^(k*2)
  refine ⟨b*C,?_⟩
  filter_upwards [hC] with t ht
  have hi : Integrable (fun ω => (fluctuation beta t ω ^ k)^2) (clocks t) := by
    simpa only [pow_mul] using fluctuation_integrable beta t (k*2)
  refine ⟨hi,?_⟩
  apply le_trans (integral_mono hi ((fluctuation_exp_integrable hc.le t).const_mul b)
    (fun ω => power_le_exp hc k (fluctuation beta t ω)))
  rw [integral_const_mul,fluctuation_exp]
  exact mul_le_mul_of_nonneg_left ht (by unfold b; positivity)

variable {ν : ProbabilityMeasure ℝ}

theorem CenteredTail.flat_limit (h : CenteredTail) {a : ℝ} (ha : 0 < a)
    (hw : TendstoInDistribution (fluctuation beta) atTop (fun x => a*x) clocks (ν : Measure ℝ)) :
    FlatLimit beta a ν := by
  refine ⟨hw,?_,?_⟩
  · intro k
    obtain ⟨_,hb⟩ := h.even_bound k
    have ht := hw.continuous_comp (g := fun x => x^k) (by fun_prop)
    have hi := (weak_second_moment ht hb).1
    have hm := ((memLp_two_iff_integrable_sq ht.aemeasurable_limit.aestronglyMeasurable).mpr
      hi).integrable (by norm_num)
    change Integrable (fun x => (a*x)^k) (ν : Measure ℝ) at hm
    simp only [mul_pow] at hm
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero k ha.ne')) _).mp hm
  · intro k
    obtain ⟨_,hb⟩ := h.even_bound k
    have ht := hw.continuous_comp (g := fun x => x^k) (by fun_prop)
    have hl := weak_mean ht hb
    simp only [Function.comp_apply,mul_pow,integral_const_mul] at hl
    exact hl

theorem variance_positive (h : GOERightTail (ν : Measure ℝ))
    (hi : Integrable (fun x => x^2) (ν : Measure ℝ)) : 0 < lawVariance ν := by
  let μ := (ν : Measure ℝ)
  have hm : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi
  by_contra! hn
  have he := ae_eq_integral_of_variance_eq_zero hm (le_antisymm hn (variance_nonneg _ _))
  obtain ⟨x,hx,hx'⟩ := (((tendsto_order.mp h).2 0 (by norm_num)).and
    (eventually_ge_atTop (∫ y, id y ∂μ))).exists
  have h0 : μ.real (Set.Ioi x) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    exact measure_mono_null (fun y hy => (hx'.trans_lt hy).ne') (ae_iff.mp he)
  change log (μ.real (Set.Ioi x)) / (x * √x) < 0 at hx
  simp [h0] at hx

theorem SubsequenceLimits.beta_limit (h : SubsequenceLimits (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail (ν : Measure ℝ))
    (hc : CenteredTail) : FlatLimit beta (cubeScale 3) ν :=
  hc.flat_limit (cubeScale_pos (by norm_num)) (h.distribution hg hf hν)

theorem SubsequenceLimits.intrinsic_limit (h : SubsequenceLimits (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail (ν : Measure ℝ))
    (hc : CenteredTail) : FlatLimit (intrinsic beta) 1 ν := by
  have hp := cubeScale_pos (by norm_num : (0 : ℝ≥0) < 3)
  have ht : Tendsto (fun t => beta t / intrinsic beta t) atTop (𝓝 (1 / cubeScale 3)) := by
    apply tendsto_const_nhds.congr
    intro t
    unfold intrinsic
    have := beta_pos t
    field_simp
  have hl := (h.beta_limit hg hf hν hc).rescale
    (Eventually.of_forall fun t => (beta_pos t).ne') ht
  rwa [one_div_mul_cancel hp.ne'] at hl

theorem SubsequenceLimits.deviation_limit (h : SubsequenceLimits (ν : Measure ℝ))
    (hg : BetaGrowth) (hf : FinitePressure) (hν : GOERightTail (ν : Measure ℝ))
    (hc : CenteredTail) :
    Tendsto (fun t => √(heightVariance t) / beta t) atTop
      (𝓝 (cubeScale 3 * √(lawVariance ν))) := by
  have hv := (h.beta_limit hg hf hν hc).variance_expansion.sqrt
  have hm (t : ℝ≥0) : 0 ≤ heightVariance t := variance_nonneg _ _
  simp only [sqrt_div (hm _),sqrt_sq (beta_pos _).le,sqrt_mul (sq_nonneg _),
    sqrt_sq (cubeScale_pos (by norm_num : (0 : ℝ≥0) < 3)).le] at hv
  exact hv

theorem SubsequenceLimits.flat_law (h : SubsequenceLimits (ν : Measure ℝ))
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hg : BetaGrowth) (hc : CenteredTail) (hf : FinitePressure)
    (d : ℕ → ℝ) {V C δ : ℝ} (hV : 0 < V) (hC : 0 < C) (hδ : 0 < δ)
    (ha : Tendsto (fun n : ℕ => d n / beta n ^ 3) atTop (𝓝 (24 / V^2)))
    (hd : ∀ᶠ n : ℕ in atTop, |d (2*n) - 2*d n| ≤ C * (n : ℝ)^(-δ) * beta n ^ 3) :
    FlatOnePointLaw := by
  have hl := h.intrinsic_limit hg hf hν hc
  have hv := variance_positive hν (hl.finite 2)
  have hr := regular_beta hg (fun _ hz => h.pressure hg hf hν hz)
  exact flat_law_of_intrinsic beta d ν hgoe hv hV hC hδ
    (fun t _ => beta_pos t) (fun _ hs _ _ hst => beta_mono (zero_lt_one.trans_le hs) hst)
    hr ha hd hl

end Calibration

end
end KPZ
