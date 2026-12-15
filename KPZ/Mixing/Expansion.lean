module

public import KPZ.Mixing.Taylor

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Real

variable {σ : LineLaw} {φ : Line → ℝ} {C a b T : ℝ} {n : ℕ}

private theorem partition (h : RegularLaw σ) (hm : MeanTest σ) (hφ : Earlier a φ)
    (hc : MomentBound σ C) (hC : 0 < C) (hT : 0 < T) (θ : ℝ) (hn : 0 < n) :
    ‖characteristic σ (extend φ θ a (a+T)) - characteristic σ φ +
      ((θ:ℂ)^2/2) * weighted σ φ (variationSum a (T/n) n)‖ ≤ 5*|θ|^3*C^3*√T*T := by
  let t := T/n
  have ht : 0 < t := by unfold t; positivity
  have he : (n:ℝ) * t = T := mul_div_cancel₀ _ (by positivity)
  have h₁ : t ≤ T := div_le_self hT.le (by exact_mod_cast hn)
  let Z := fun i => characteristic σ (extend φ θ a (knot a t i))
  let Y := fun i => weighted σ φ (square t (knot a t i))
  have hu (i : ℕ) (hi : i ∈ Finset.range n) :
      ‖Z (i+1)-Z i + (θ:ℂ)^2/2 * Y i‖ ≤ 5*|θ|^3*C^3*√T*t := by
    have hi' : (i:ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    have ha : a ≤ knot a t i := le_add_of_nonneg_right (by positivity)
    have hb : knot a t i - a ≤ T := by
      rw [knot,add_sub_cancel_left]
      exact (mul_le_mul_of_nonneg_right hi' ht.le).trans_eq he
    unfold Z Y
    rw [knot_next]
    exact step h hm hφ hc hC ha ht h₁ hb θ
  have hh := (norm_sum_le (Finset.range n) (fun i => Z (i+1)-Z i + (θ:ℂ)^2/2 * Y i)).trans
    (Finset.sum_le_sum hu)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub Z,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hh
  unfold Z Y at hh
  rw [weighted_sum h hφ.measurable,knot_zero,extend_self,show knot a t n = a+T by rw [knot,he]]
    at hh
  exact hh.trans_eq (by rw [← mul_assoc,mul_comm (n:ℝ),mul_assoc,he])

def exponent (σ : LineLaw) (θ : ℝ) := θ^2/2 * second σ 1

theorem expansion (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (hφ : Earlier a φ) (hc : MomentBound σ C) (hC : 0 < C) (hab : a < b) (θ : ℝ) :
    ‖characteristic σ (extend φ θ a b) -
      characteristic σ φ * ↑(1-exponent σ θ*(b-a))‖ ≤ 5*|θ|^3*C^3*√(b-a)*(b-a) := by
  have he := weighted_variation h hm hl hφ.measurable a (sub_pos.mpr hab)
  let z := characteristic σ (extend φ θ a b) - characteristic σ φ
  have hv := ((he.const_mul ((θ:ℂ)^2/2)).const_add z).norm
  have hw := le_of_tendsto hv (b := 5*|θ|^3*C^3*√(b-a)*(b-a)) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [add_sub_cancel,z] using partition h hm hφ hc hC (sub_pos.mpr hab) θ hn)
  apply le_trans _ hw
  exact le_of_eq (congrArg norm (by unfold z exponent; push_cast; ring))


theorem exponent_nonneg (h : RegularLaw σ) (θ : ℝ) : 0 ≤ exponent σ θ :=
  mul_nonneg (by positivity) (h.second_pos (by norm_num : (0:ℝ)<1)).le

private theorem exp_approx {x : ℝ} (hx : 0 ≤ x) :
    |(1-x)-exp (-x)| ≤ x^2 := by
  have h₁ := add_one_le_exp (-x)
  have h₂ : exp (-x) ≤ 1-x+x^2 := by
    rw [exp_neg,inv_eq_one_div]
    apply le_trans (one_div_le_one_div_of_le (by positivity) (add_one_le_exp x))
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_nonneg hx 3]
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,sq_nonneg x]

def factor (σ : LineLaw) (θ t : ℝ) : ℂ := exp (-(exponent σ θ*t))

@[simp] theorem factor_zero (σ : LineLaw) (θ : ℝ) : factor σ θ 0 = 1 := by simp [factor]

theorem factor_add (σ : LineLaw) (θ a b : ℝ) :
    factor σ θ (a+b) = factor σ θ a * factor σ θ b := by
  simp [factor,mul_add,exp_add]
  exact mul_comm _ _

theorem factor_le (h : RegularLaw σ) (θ : ℝ) (hT : 0 ≤ T) : ‖factor σ θ T‖ ≤ 1 := by
  rw [factor,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (exponent_nonneg h _) hT)

theorem local_factor (h : RegularLaw σ) (hm : MeanTest σ) (hl : LimitMixing σ)
    (hφ : Earlier a φ) (hc : MomentBound σ C) (hC : 0 < C) (hab : a < b) (θ : ℝ) :
    ‖characteristic σ (extend φ θ a b) - characteristic σ φ * factor σ θ (b-a)‖ ≤
      (5*|θ|^3*C^3*√(b-a)+(exponent σ θ)^2*(b-a))*(b-a) := by
  have he := expansion h hm hl hφ hc hC hab θ
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (characteristic σ φ * ↑(1-exponent σ θ*(b-a))) _).trans
  rw [add_mul]
  apply add_le_add he
  rw [← mul_sub,norm_mul,factor,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (abs_nonneg _) (characteristic_le _ _)).trans
  exact (exp_approx (mul_nonneg (exponent_nonneg h _) (sub_nonneg.mpr hab.le))).trans_eq
    (by ring)

end
end KPZ.Mixing
