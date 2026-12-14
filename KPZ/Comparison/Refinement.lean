module

public import KPZ.Comparison.Partition

@[expose] public section

namespace KPZ.Comparison

open Penalty Real
noncomputable section

variable {a s w p : ℝ} {A : Point → ℝ}

theorem partition_convolution (ha : 1 ≤ a) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*p*w^2) (hn : 0 ≤ p) (h : ∀ y, 0 ≤ A y) (m S z) :
    2*(p*exp 2) * ∑ y ∈ S, kernel w (a+s^2) z y * partition w a A (m+1) S y ≤
      partition w a A (m+1) S z := by
  simp only [partition,mul_add,mul_one,Finset.sum_add_distrib,Finset.mul_sum]
  apply add_le_add
  · rw [← Finset.mul_sum]
    exact kernel_mass ha hw hs hs' hp hn z S
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  have hh := kernel_convolution ha hw hs hs' hp hn z x S
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (h x)) (partition_pos h _ _ _ _ _).le)
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun y _ => by ring)

theorem partition_refine (ha : 1 ≤ a) (hw : 1 ≤ w) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : s^3 = 8192*p*w^2) (hn : 0 ≤ p) (h : ∀ y, 0 ≤ A y) (m S z) :
    partition w (a+s^2) (fun y => A y + p*exp 2) m S z ≤
      2 * partition w a (fun y => 2*A y) m S z := by
  let B := fun y => 2*A y
  have hb (y : Point) : 0 ≤ B y := mul_nonneg (by norm_num) (h y)
  induction m generalizing S z with
  | zero => norm_num [partition]
  | succ m ih =>
    let P := partition w (a+s^2) (fun y => A y + p*exp 2) m
    let Q := partition w a B m
    let R := partition w a B (m+1) S
    have he (y : Point) (_ : y ∈ S) :
        kernel w (a+s^2) z y * (A y + p*exp 2) * P (S.erase y) y ≤
          kernel w a z y * B y * Q (S.erase y) y +
            2*(p*exp 2)*(kernel w (a+s^2) z y * R y) := by
      have h₁ := h y
      have h₂ := kernel_pos w (a+s^2) z y
      apply (mul_le_mul_of_nonneg_left (ih (S.erase y) y) (by positivity)).trans
      change _ * (2 * Q (S.erase y) y) ≤ _
      rw [show kernel w (a+s^2) z y * (A y + p*exp 2) * (2*Q (S.erase y) y) =
        kernel w (a+s^2) z y * B y * Q (S.erase y) y +
          2*(p*exp 2)*(kernel w (a+s^2) z y * Q (S.erase y) y) by unfold B; ring]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (kernel_le hw _ _ _ _) (hb y)) (partition_pos hb _ _ _ _ _).le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (partition_mono hb (Finset.erase_subset _ _)
          (Nat.le_succ m) _ _ _) h₂.le) (by positivity)
    rw [partition]
    apply (add_le_add le_rfl (Finset.sum_le_sum he)).trans
    rw [Finset.sum_add_distrib,← add_assoc,← Finset.mul_sum]
    change R z + _ ≤ 2 * R z
    rw [two_mul (R z)]
    exact add_le_add le_rfl (partition_convolution ha hw hs hs' hp hn hb m S z)

end
end KPZ.Comparison
