module

public import KPZ.Comparison.Kernel

@[expose] public section

namespace KPZ.Comparison

open Penalty Real
noncomputable section

def partition (w a : ℝ) (A : Point → ℝ) : ℕ → Finset Point → Point → ℝ
  | 0, _, _ => 1
  | m+1, S, z =>
    1 + ∑ y ∈ S, kernel w a z y * A y * partition w a A m (S.erase y) y

variable {w a : ℝ} {A B : Point → ℝ} {m l : ℕ} {S T : Finset Point}

theorem partition_one (h : ∀ y, 0 ≤ A y) (w a m S z) :
    1 ≤ partition w a A m S z := by
  induction m generalizing S z with
  | zero => exact le_rfl
  | succ m ih =>
    rw [partition]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg
      (mul_nonneg (kernel_pos _ _ _ _).le (h y)) (zero_le_one.trans (ih _ _)))

theorem partition_pos (h : ∀ y, 0 ≤ A y) (w a m S z) :
    0 < partition w a A m S z :=
  zero_lt_one.trans_le (partition_one h _ _ _ _ _)

theorem partition_zero (h : ∀ y ∈ S, A y = 0) (w a m z) : partition w a A m S z = 1 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [partition,Finset.sum_eq_zero (fun y hy => by rw [h y hy,mul_zero,zero_mul]),add_zero]

theorem partition_mono (h : ∀ y, 0 ≤ A y) (ht : S ⊆ T) (hm : m ≤ l) (w a z) :
    partition w a A m S z ≤ partition w a A l T z := by
  induction m generalizing l S T z with
  | zero => exact partition_one h _ _ _ _ _
  | succ m ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [partition,partition]
      apply add_le_add le_rfl
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg ht fun y _ _ =>
        mul_nonneg (mul_nonneg (kernel_pos _ _ _ _).le (h y)) (partition_pos h _ _ _ _ _).le)
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (ih (Finset.erase_subset_erase y ht) (by omega) y)
        (mul_nonneg (kernel_pos _ _ _ _).le (h y))

theorem partition_square (h : ∀ y, 0 ≤ A y) (h' : ∀ y, 0 ≤ B y)
    (he : ∀ y, A y ≤ B y^2) (w a m S z) :
    partition w a A m S z ≤ partition (2*w) a B m S z ^ 2 := by
  induction m generalizing S z with
  | zero => simp [partition]
  | succ m ih =>
    let f (y : Point) := kernel (2*w) a z y * B y * partition (2*w) a B m (S.erase y) y
    have hf (y : Point) (_ : y ∈ S) : 0 ≤ f y :=
      mul_nonneg (mul_nonneg (kernel_pos _ _ _ _).le (h' y)) (partition_pos h' _ _ _ _ _).le
    have hs (y : Point) (_ : y ∈ S) :
        kernel w a z y * A y * partition w a A m (S.erase y) y ≤ f y ^ 2 := by
      rw [kernel_sq]
      unfold f
      rw [mul_pow,mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (he _) (sq_nonneg _))
        (ih _ _) (partition_pos h _ _ _ _ _).le (by positivity)
    rw [partition,partition]
    apply (add_le_add le_rfl (Finset.sum_le_sum hs)).trans
    change 1 + ∑ y ∈ S, f y^2 ≤ (1+∑ y ∈ S, f y)^2
    linarith [Finset.sum_sq_le_sq_sum_of_nonneg hf,Finset.sum_nonneg hf]

end
end KPZ.Comparison
