module

public import KPZ.Series
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

def jump (b : ℝ) (x y : ℤ) := exp (1-b*|(y:ℝ)-x|)

theorem jump_pos (b : ℝ) (x y : ℤ) : 0 < jump b x y := exp_pos _

variable {b : ℝ}

private theorem geometric_bound (hb : 0 < b) (hb' : b ≤ 1) :
    (1-exp (-b))⁻¹ ≤ 2/b := by
  have h : 0 < 1-exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [← one_div,div_le_div_iff₀ h hb]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos (-b)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right hb' h.le]

private theorem lattice_bound (hb : 0 < b) (hb' : b ≤ 1) :
    (∑' k : ℤ, exp (-(b*|(k:ℝ)|))) ≤ 4/b := by
  have h₁ := (exp_pos (-b)).le
  have h₂ := exp_lt_one_iff.mpr (show -b < 0 by linarith)
  have hs := (summable_geometric_of_lt_one h₁ h₂).mul_left (2:ℝ)
  rw [← tsum_nat_add_neg_add_one (summable_exp_abs hb)]
  apply le_trans _ (show (∑' i : ℕ, 2*exp (-b)^i) ≤ 4/b by
    rw [tsum_mul_left,tsum_geometric_of_lt_one h₁ h₂]
    exact (mul_le_mul_of_nonneg_left (geometric_bound hb hb') (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  apply (summable_exp_abs hb).nat_add_neg_add_one.tsum_le_tsum _ hs
  intro i
  simp only [Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)]
  rw [← exp_nat_mul,mul_neg,mul_comm (i:ℝ),two_mul]
  exact add_le_add le_rfl (exp_monotone (by linarith))

theorem jump_summable (hb : 0 < b) (x : ℤ) : Summable (jump b x) := by
  have hs := (Equiv.subRight x).summable_iff.mpr (summable_exp_abs hb)
  unfold jump
  simpa [Function.comp,exp_sub,div_eq_mul_inv,exp_neg] using hs.mul_left (exp 1)

theorem jump_sum (hb : 0 < b) (hb' : b ≤ 1) (x : ℤ) :
    (∑' y : ℤ, jump b x y) ≤ 4*exp 1/b := by
  have hs := (Equiv.subRight x).tsum_eq (fun k : ℤ => exp (-(b*|(k:ℝ)|)))
  simp only [Equiv.subRight_apply,Int.cast_sub] at hs
  simp only [jump,sub_eq_add_neg (1:ℝ),exp_add,tsum_mul_left]
  rw [hs]
  exact (mul_le_mul_of_nonneg_left (lattice_bound hb hb') (exp_pos _).le).trans_eq (by ring)

end
end KPZ.MarkedRows
