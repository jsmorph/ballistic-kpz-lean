module

public import KPZ.Comparison.Projection
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace KPZ.Comparison

open Penalty Real
noncomputable section

variable {a b s w u v : ℝ}

theorem shifted_sum (ha : 0 < a) (hu : a ≤ 1) (m : ℝ) (S : Finset ℤ) :
    ∑ i ∈ S, exp (-a * |(i:ℝ)-m|) ≤ 9/a := by
  have h (i : ℤ) (hi : i ∈ S) :
      exp (-a * |(i:ℝ)-m|) ≤ 3 * exp (-a*((i-⌊m⌋).natAbs:ℝ)) := by
    have he : |(i:ℝ)-⌊m⌋| ≤ |(i:ℝ)-m| + 1 := by
      apply (abs_sub_le _ m _).trans
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le m))]
      linarith [Int.lt_floor_add_one m]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      exp_one_lt_three.le (exp_pos _).le)
    rw [← exp_add,exp_le_exp,abs_cast,Int.cast_sub]
    linarith [mul_le_mul_of_nonneg_left he ha.le]
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.mul_sum,show (9:ℝ)/a = 3*(3/a) by ring]
  exact mul_le_mul_of_nonneg_left (Lattice.line_sum ha hu _ _) (by norm_num)

def stripe (a b m : ℝ) (z i : Point) :=
  exp (-a*|(i.1:ℝ)-z.1| + -b*|((i.2:ℝ)-z.2)-m*((i.1:ℝ)-z.1)|)

theorem stripe_sum (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (m : ℝ) (z : Point) (S : Finset Point) :
    ∑ i ∈ S, stripe a b m z i ≤ 3/a*(9/b) := by
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  have hi : S ⊆ I ×ˢ J := fun p hp => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => (exp_pos _).le)).trans
  rw [Finset.sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Lattice.line_sum ha ha' z.1 I) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [exp_add,← Finset.mul_sum,abs_cast,Int.cast_sub,sub_sub]
  exact mul_le_mul_of_nonneg_left (shifted_sum hb hb' _ _) (exp_pos _).le

end
end KPZ.Comparison
