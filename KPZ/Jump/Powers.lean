module

public import KPZ.Jump.Increment

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def slopeExp (l x : ℝ) := (exp (l*x)-1)/l

@[fun_prop] theorem continuous_slopeExp (l : ℝ) : Continuous (slopeExp l) := by
  unfold slopeExp
  fun_prop

theorem exp_change (x : ℝ) : |exp x - 1| ≤ |x| *exp |x| := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h₁
  rw [abs_le]
  constructor
  · linarith only [add_one_le_exp x,neg_le_abs x,
      le_mul_of_one_le_right (abs_nonneg x) (one_le_exp_iff.mpr (abs_nonneg x))]
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self x) (exp_pos x).le
  have h₃ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_abs_self x)) (abs_nonneg x)
  linarith only [h₁,h₂,h₃]

theorem exp_error₂ (x : ℝ) : |exp x-1-x| ≤ |x|^2*exp |x| := by
  rw [abs_of_nonneg (by linarith only [add_one_le_exp x] : 0 ≤ exp x-1-x)]
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (exp_change x) (abs_nonneg x)
  rw [← abs_mul] at h₂
  linarith only [h₁,(abs_le.mp h₂).2]

theorem slope_bound (hl : 0 < l) (x : ℝ) :
    |slopeExp l x| ≤ |x| *exp (l*|x|) ∧
    |slopeExp l x - x| ≤ l*|x|^2*exp (l*|x|) := by
  have h₁ := exp_change (l*x)
  have h₂ := exp_error₂ (l*x)
  rw [abs_mul,abs_of_pos hl] at h₁ h₂
  rw [slopeExp,abs_div,abs_of_pos hl,div_le_iff₀ hl,div_sub' hl.ne',
    abs_div,abs_of_pos hl,div_le_iff₀ hl]
  constructor
  · exact h₁.trans_eq (by ring)
  exact h₂.trans_eq (by ring)

theorem slope_power (hl : 0 < l) (x : ℝ) (k : ℕ) :
    |slopeExp l x ^ k - x^k| ≤ k*l*|x|^(k+1)*exp (k*l*|x|) := by
  cases k with
  | zero => simp
  | succ k =>
    apply (abs_pow_sub_pow_le _ _ _).trans
    have h₁ := slope_bound hl x
    have hm := max_le h₁.1 (le_mul_of_one_le_right (abs_nonneg x)
      (one_le_exp_iff.mpr (by positivity)))
    rw [Nat.succ_sub_one]
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h₁.2 (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (by positivity) hm k) (by positivity) (by positivity))
    rw [mul_pow,← exp_nat_mul,show (↑(k+1:ℕ):ℝ)*l*|x| = l*|x| + k*(l*|x|) by push_cast;ring,
      exp_add,pow_succ,pow_succ]
    exact le_of_eq (by ring)

def approxCost (k : ℕ) := k * momentCost (k+1)

theorem approxCost_nonneg (k : ℕ) : 0 ≤ approxCost k :=
  mul_nonneg (Nat.cast_nonneg _) (momentCost_pos _).le

theorem approx_power (hl : 0 < l) (hk : k*l ≤ 1/4) (x : ℝ) :
    |slopeExp l x ^ k - x^k| ≤ approxCost k * l * exp (|x|/2) := by
  apply (slope_power hl x k).trans
  have h₁ := pow_exp (k+1) x
  have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (abs_nonneg x))
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ k*l by positivity)) h₂ (exp_pos _).le
      (by have := momentCost_pos (k+1);positivity))
  rw [show |x|/2 = |x|/4 + (1:ℝ)/4*|x| by ring,exp_add]
  exact le_of_eq (by unfold approxCost;ring)

end
end KPZ.Jump
