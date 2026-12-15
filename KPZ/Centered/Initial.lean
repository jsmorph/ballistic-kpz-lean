module

public import KPZ.Centered.Upper
public import KPZ.Fields.WindowLower
public import KPZ.Fields.BridgeLower

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

namespace Regime

variable (R : Regime)
include R

theorem second_moment :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ t/2 →
      MemLp (Q0 t 0 x) 2 (clocks t) ∧
      (∫ ω, Q0 t 0 x ω ^ 2 ∂clocks t) ≤ C*(B t x+beta t)^2 := by
  obtain ⟨C,p,hC,hp,h⟩ := R.absolute
  have hp' : 0 < p := by linarith
  have hc : 0 < C := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*p)
  have hm₀ : 0 < m := by exact_mod_cast (by linarith : 0 < (m:ℝ))
  have hm' : p*(2:ℝ≥0∞).toReal ≤ m := by norm_num; linarith
  let A := 5 * (Nat.factorial (m+2):ℝ)
  let D := (1+2^m*A*Response.shellSum)^(2:ℝ≥0∞).toReal⁻¹
  refine ⟨1+(D*C)^2,le_add_of_nonneg_right (sq_nonneg _),?_⟩
  filter_upwards [h] with t h x hx
  have hb := beta_pos t
  have hx₀ := B_nonneg t x
  have hA : 0 < A := by unfold A; positivity
  have hl : Response.NormBound (clocks t) (Q0 t 0 x) 2 (D*(C*(B t x+beta t))) := by
    apply Response.norm_of_tail (by norm_num) (by norm_num) hm₀ hm' (by positivity) hA
      (measurable_Q0 _ _ _)
    intro u hu
    rw [mul_left_comm,← mul_assoc]
    apply (h u hu x hx).trans
    have hu₀ := zero_lt_one.trans_le hu
    have he := (div_le_iff₀ (by positivity : 0 < (Nat.factorial (m+2):ℝ))).mp
      (pow_div_factorial_le_exp u hu₀.le (m+2))
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
    unfold A
    linarith only [he]
  refine ⟨hl.finite,?_⟩
  have hh := (abs_le.mp ((hl.mul (r := 1) hl).mean le_rfl)).2
  simp only [Pi.mul_apply,← sq] at hh
  apply hh.trans
  rw [← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

theorem near_upper : NearUpper := by
  obtain ⟨C,p,hC,hp,h⟩ := R.absolute
  obtain ⟨D,hD,hd⟩ := R.mean_shape
  obtain ⟨K,hK,hk⟩ := R.contraction.shape
  let A := C*(D*(K+1)+1)
  have hc : 0 < C := by linarith
  have hd' : 0 < D := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hq : (1/2:ℝ) < 1 := by norm_num
  let d := reachRate (1/2)
  have hd₀ : 0 < d := reachRate_pos hq
  have ht₀ := (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨A+6,p,1/2,by positivity,by linarith,by norm_num,?_⟩
  filter_upwards [h,hd,hk,eventually_gt_atTop 0,
    ht₀.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (1/d))]
    with t h hd hk ht hu' u hu hu₁ x y hxy
  have ht' := NNReal.coe_pos.mpr ht
  have hu₀ := zero_lt_one.trans_le hu
  have hz : |((y-x:ℤ):ℝ)| ≤ 32*spatialWidth t := by rwa [Int.cast_sub]
  obtain ⟨hv,hw⟩ := hk _ hz
  rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos ht',div_le_iff₀ ht'] at hv
  have h₁ : |((y-x:ℤ):ℝ)| ≤ t/2 := by linarith
  have h₂ := hd t le_rfl (by linarith) (y-x) (by linarith)
  rw [shapeCost,Int.cast_zero,sub_zero] at hw
  have h₃ : B t (y-x)+beta t ≤ (D*(K+1)+1)*beta t := by
    linarith only [h₂,mul_le_mul_of_nonneg_left hw hd'.le]
  have h₄ : C*u^p*(B t (y-x)+beta t) ≤ (A+6)*beta t*u^p := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ C*u^p by positivity),
      mul_pos (beta_pos t) (rpow_pos_of_pos hu₀ p)]
  have h₅ : exp (-d*t) ≤ exp (-u) := by
    apply exp_monotone
    change 1/d ≤ (t:ℝ)^(1/2:ℝ) at hu'
    rw [div_le_iff₀ hd₀] at hu'
    have h₆ := mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ (t:ℝ)^(1/2:ℝ))
    rw [← mul_assoc,← rpow_add ht',add_halves,rpow_one] at h₆
    linarith
  apply (affordable_shift _ _ _ _).trans
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add
    (h u hu (y-x) h₁) (inaccessible_le ht hq (i := 0) (j := y-x)
      (by rw [Int.cast_zero,sub_zero];linarith))).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    by_contra he
    obtain ⟨he,hf⟩ := not_or.mp he
    have hr : passageScore 0 (y-x) ω ≠ ⊥ := hf
    apply hω
    exact (affordable_of_reachable _ hr).mono
      ((le_abs_self _).trans ((le_of_not_gt he).trans h₄))
  change _ + exp (-d*t) ≤ _
  linarith only [h₅,mul_pos hA (exp_pos (-u))]

theorem central_window (h : BetaGrowth) : WindowTail :=
  (R.near_upper.fan h).window h

end Regime

end
end KPZ.Centered
