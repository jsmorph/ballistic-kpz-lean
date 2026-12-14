module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
noncomputable section

def GOERightTail (ν : Measure ℝ) : Prop :=
  Tendsto (fun x : ℝ => log (ν.real (Set.Ioi x)) / (x * √x)) atTop (𝓝 (-(2/3)))

namespace GOERightTail

variable {ν : Measure ℝ} {a q : ℝ}

private def weight (a x : ℝ) := exp ((2/3)*a*(x-1)*√(x-1))

private theorem tail_pos (h : GOERightTail ν) :
    ∀ᶠ x : ℝ in atTop, 0 < ν.real (Set.Ioi x) := by
  filter_upwards [(tendsto_order.mp h).2 0 (by norm_num)] with x hx
  exact lt_of_le_of_ne measureReal_nonneg (fun he => by simp [← he] at hx)

private theorem tail_bound (h : GOERightTail ν) (ha : a < 1) :
    ∀ᶠ x : ℝ in atTop, ν.real (Set.Ioi x) * exp ((2/3)*a*x*√x) ≤ exp (-x) := by
  let δ := (1-a)/3
  have hδ : 0 < δ := by unfold δ; linarith
  have hl := tendsto_order.mp h |>.2 (-(2/3)+δ) (by linarith)
  filter_upwards [hl,h.tail_pos,eventually_gt_atTop 0,tendsto_sqrt_atTop.eventually
    (eventually_ge_atTop (1/δ))] with x hx he hp hs
  rw [← exp_log he,← exp_add,exp_le_exp]
  have h1 := (div_lt_iff₀ (by positivity : 0 < x * √x)).mp hx
  have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hs) hp.le
  unfold δ at h1 h2
  linarith

private theorem weight_le (ha : 0 < a) {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ y + 1) :
    weight a x ≤ exp ((2/3)*a*y*√y) := by
  apply exp_monotone
  have h : x-1 ≤ y := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) (sqrt_le_sqrt h)
    (sqrt_nonneg _) (by positivity)

variable [IsProbabilityMeasure ν]

private theorem weight_integrable (h : GOERightTail ν) (ha : 0 < a) (ha' : a < 1) :
    Integrable (weight a) ν := by
  let s (n : ℕ) := Set.Ioc (n : ℝ) (n+1)
  have hw (x : ℝ) : 0 ≤ weight a x := (exp_pos _).le
  have he (x : ℝ) : ‖weight a x‖ = weight a x := Real.norm_of_nonneg (hw x)
  have hi (n : ℕ) : IntegrableOn (weight a) (s n) ν := by
    apply IntegrableOn.of_bound (measure_lt_top _ _) (by unfold weight; fun_prop)
      (exp ((2/3)*a*n*√n))
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro x hx
    rw [he]
    exact weight_le ha (Nat.cast_nonneg n) hx.2
  have hsum : Summable (fun n : ℕ => ∫ x in s n, ‖weight a x‖ ∂ν) := by
    apply Summable.of_norm_bounded_eventually summable_exp_neg_nat
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (tail_bound h ha')] with n hn
    simp only [he]
    rw [Real.norm_of_nonneg (integral_nonneg hw)]
    apply le_trans _ hn
    have hb := setIntegral_mono_on (hi n) (integrableOn_const (C := exp ((2/3)*a*n*√n)))
      measurableSet_Ioc (fun _ hx => weight_le ha (Nat.cast_nonneg n) hx.2)
    rw [setIntegral_const,smul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (measureReal_mono Set.Ioc_subset_Ioi_self)
      (exp_pos _).le)
  have hnon : IntegrableOn (weight a) (Set.Iic 0) ν := by
    apply IntegrableOn.of_bound (measure_lt_top _ _) (by unfold weight; fun_prop) 1
    apply ae_restrict_of_forall_mem measurableSet_Iic
    intro x hx
    simp [weight,sqrt_eq_zero_of_nonpos (by linarith [show x ≤ 0 from hx] : x-1 ≤ 0)]
  rw [← integrableOn_univ]
  apply (hnon.union (integrableOn_iUnion_of_summable_integral_norm hi hsum)).mono_set
  intro x _
  rcases le_or_gt x 0 with hx|hx
  · exact Or.inl hx
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show ⌈x⌉₊ ≠ 0 by exact (Nat.ceil_pos.mpr hx).ne')
  have h1 := Nat.le_ceil x
  have h2 := Nat.ceil_lt_add_one hx.le
  rw [hm,Nat.cast_succ] at h1 h2
  exact Or.inr (Set.mem_iUnion.mpr ⟨m,⟨by linarith,h1⟩⟩)

private theorem young (ha : 0 < a) (hq : 0 ≤ q) (x : ℝ) :
    exp (q*x) ≤ exp (q + q^3 / (3*a^2)) * weight a x := by
  rw [weight,← exp_add,exp_le_exp]
  rcases le_or_gt x 1 with hx|hx
  · rw [sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hx),mul_zero,add_zero]
    exact (mul_le_of_le_one_right hq hx).trans (le_add_of_nonneg_right (by positivity))
  have hy := sub_pos.mpr hx
  have h := mul_nonneg (sq_nonneg (q-a*√(x-1))) (show 0 ≤ q+2*a*√(x-1) by positivity)
  have h1 := sq_sqrt hy.le
  have h2 := congrArg (fun u => u*√(x-1)) h1
  field_simp
  linarith [congrArg (fun u => q*a^2*u) h1,congrArg (fun u => a^3*u) h2]

theorem integrable_exp (h : GOERightTail ν) (hq : 0 ≤ q) :
    Integrable (fun x => exp (q*x)) ν := by
  have hi := weight_integrable h (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  apply (hi.const_mul (exp (q + q^3 / (3*(1/2)^2)))).mono' (by fun_prop)
  exact Eventually.of_forall fun x => (Real.norm_of_nonneg (exp_pos _).le).le.trans
    (young (by norm_num : (0 : ℝ) < 1/2) hq x)

theorem mgf_pos (h : GOERightTail ν) (hq : 0 ≤ q) : 0 < ∫ x, exp (q*x) ∂ν := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
    (h.integrable_exp hq)).mpr
  simp [Function.support, (exp_pos _).ne']

private theorem log_upper (h : GOERightTail ν) (ha : 0 < a) (ha' : a < 1)
    (hq : 0 ≤ q) :
    log (∫ x, exp (q*x) ∂ν) ≤ q + q^3 / (3*a^2) + log (∫ x, weight a x ∂ν) := by
  have hi := weight_integrable h ha ha'
  have hm := integral_mono (h.integrable_exp hq) (hi.const_mul _) (young ha hq)
  rw [integral_const_mul] at hm
  have hp : 0 < ∫ x, weight a x ∂ν :=
    pos_of_mul_pos_right ((h.mgf_pos hq).trans_le hm) (exp_pos _).le
  have hl := log_le_log (h.mgf_pos hq) hm
  rwa [log_mul (exp_pos _).ne' hp.ne',log_exp] at hl

private theorem log_lower (h : GOERightTail ν) (hq : 0 ≤ q)
    (hp : 0 < ν.real (Set.Ioi (q^2))) :
    q^3 + log (ν.real (Set.Ioi (q^2))) ≤ log (∫ x, exp (q*x) ∂ν) := by
  have hb := mul_meas_ge_le_integral_of_nonneg (f := fun x => exp (q*x))
    (Eventually.of_forall fun _ => (exp_pos _).le) (h.integrable_exp hq) (exp (q^3))
  have hm : Set.Ioi (q^2) ⊆ {x | exp (q^3) ≤ exp (q*x)} := by
    intro x hx
    apply exp_monotone
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hx).le hq
  have hl := log_le_log (mul_pos (exp_pos _) hp)
    ((mul_le_mul_of_nonneg_left (measureReal_mono hm) (exp_pos _).le).trans hb)
  rwa [log_mul (exp_pos _).ne' hp.ne',log_exp] at hl

theorem laplace (h : GOERightTail ν) :
    Tendsto (fun q : ℝ => log (∫ x, exp (q*x) ∂ν) / q^3) atTop (𝓝 (1/3)) := by
  have hs : Tendsto (fun q : ℝ => q^2) atTop atTop := tendsto_pow_atTop (by decide)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hl := ((show Tendsto _ _ _ from h).comp hs).const_add 1
    have hlb : b < (1 : ℝ) + -(2/3) := by linarith
    filter_upwards [hl.eventually (lt_mem_nhds hlb),hs.eventually h.tail_pos,
      eventually_gt_atTop 0] with q hq hp hpos
    change b < 1 + log (ν.real (Set.Ioi (q^2))) / (q^2 * √(q^2)) at hq
    rw [sqrt_sq hpos.le,← pow_succ] at hq
    apply hq.trans_le
    rw [← div_self (pow_ne_zero 3 hpos.ne'),← add_div]
    exact div_le_div_of_nonneg_right (h.log_lower hpos.le hp) (by positivity)
  · intro b hb
    have hcont : ContinuousAt (fun a : ℝ => 1 / (3*a^2)) 1 := by fun_prop (disch := norm_num)
    have hl : ∀ᶠ a : ℝ in 𝓝[<] 1, 1 / (3*a^2) < b := by
      exact (hcont.tendsto.eventually (gt_mem_nhds (show 1 / (3*(1:ℝ)^2) < b by simpa using hb))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨a,hab,ha,ha'⟩ := (hl.and ((show ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a from
      (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
        eventually_mem_nhdsWithin)).exists
    let C := log (∫ x, weight a x ∂ν)
    have hc : Tendsto (fun q : ℝ => q^3) atTop atTop := tendsto_pow_atTop (by decide)
    have hu := (((hs.const_div_atTop 1).add_const (1 / (3*a^2))).add (hc.const_div_atTop C))
    rw [zero_add,add_zero] at hu
    filter_upwards [hu.eventually (gt_mem_nhds hab),eventually_gt_atTop 0] with q hq hp
    apply lt_of_le_of_lt _ hq
    apply le_trans (div_le_div_of_nonneg_right (h.log_upper ha ha' hp.le) (by positivity))
    change (q + q^3 / (3*a^2) + C) / q^3 ≤ 1 / q^2 + 1/(3*a^2) + C / q^3
    exact le_of_eq (by field_simp)

end GOERightTail

end
end KPZ
