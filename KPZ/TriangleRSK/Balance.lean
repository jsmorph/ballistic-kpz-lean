module

public import KPZ.TriangleRSK.Layers

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

def balance (x : Table n) : ℕ → ℝ
  | 0 => 0
  | k+1 => line k (read x) - balance x k

theorem balance_congr (h : ∀ i j : ℕ, i+j<k → read x i j = read y i j) :
    balance x k = balance y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [balance,balance,ih (fun i j hh => h i j (by omega)),
      line_congr (g := read y) (fun i j hh => h i j (by omega))]

theorem balance_sum (hk : k ≤ n) (x : Table n) :
    balance x k = ∑ p, if p.1.1+p.1.2<k then
      (if (p.1.1+p.1.2+1)%2=k%2 then x p else -x p) else 0 := by
  induction k with
  | zero => simp [balance]
  | succ k ih =>
    rw [balance,line_sum hk,ih (by omega),← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> first | omega | ring

theorem alternating_eq (x : Table n) : alternating x = balance x n := by
  rw [balance_sum le_rfl]
  exact Finset.sum_congr rfl fun p _ => (ite_eq_left p.property).symm

theorem line_step (hk : k<n) (x : Table n) :
    line k (read (step k x)) = line k (read x) + line k (lower x) := by
  rw [← line_add]
  exact line_congr fun _ _ h => step_new hk h x

theorem line_reflect (hk : k+2<n) (x : Table n) :
    line k (read (step (k+2) x)) = line k (lower x) + line k (upper x) - line k (read x) := by
  rw [← line_add,← line_sub]
  exact line_congr fun _ _ h => step_reflect hk (by unfold selected; omega) x

theorem step_inner (hk : k+2<n) (x : Table n) :
    balance (step (k+2) x) k = balance (step k x) k := by
  apply balance_congr
  intro i j hij
  by_cases h : (i+j)%2=k%2
  · rw [step_reflect hk (by unfold selected; omega),step_reflect (k := k)
      (by omega) (by unfold selected; omega)]
  rw [step_old (by omega) (by unfold selected; omega),step_old (by omega) (by unfold selected; omega)]

theorem step_prior (hk : k+2<n) (x : Table n) :
    balance (step (k+2) x) (k+1) =
      line k (upper x) - 2*line k (read x) + balance (step k x) (k+1) := by
  rw [balance,balance,line_reflect hk,step_inner hk,line_step (by omega)]
  ring

theorem balance_succ (x : Table n) (k : ℕ) :
    balance x (k+1) = line k (read x) - balance x k := rfl

theorem step_balance (hk : k<n) (x : Table n) :
    balance (step k x) (k+1) = line k (read x) + balance x k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [balance_succ,line_step hk]
    simp [line,lower,balance]
  | one =>
    have h₁ : line 0 (read (step 1 x)) = line 0 (read x) :=
      line_congr fun _ _ h => step_old (by omega) (by unfold selected; omega) _
    have h₂ : line 1 (lower x) = 2*line 0 (read x) := by
      simp [line,Finset.sum_range_succ,lower,two_mul]
    rw [balance_succ,line_step hk,balance_succ _ 0,h₁,balance_succ x 0,h₂]
    simp only [balance]
    ring
  | more k ih _ =>
    have h : line (k+1) (read (step (k+2) x)) = line (k+1) (read x) :=
      line_congr fun _ _ h => step_old (by omega) (by unfold selected; omega) _
    rw [balance_succ,line_step hk,balance_succ,h,step_prior hk,ih (by omega),
      balance_succ x (k+1),balance_succ x k]
    linarith only [layers x k]

theorem cumulative (hk : k ≤ n) (x : Table n) :
    balance (stages n k x) k = ∑ p, if p.1.1+p.1.2<k then x p else 0 := by
  induction k with
  | zero => simp [balance]
  | succ k ih =>
    have he : line k (read (stages n k x)) = line k (read x) :=
      line_congr fun _ _ h => stages_free h.ge x
    rw [stages_succ,step_balance hk,he,ih (by omega),line_sum hk,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> first | omega | ring

theorem trace (x : Table n) : alternating (stages n n x) = ∑ p, x p := by
  rw [alternating_eq,cumulative le_rfl]
  exact Finset.sum_congr rfl fun p _ => ite_eq_left p.property

end RSK

end
end KPZ.Triangle
