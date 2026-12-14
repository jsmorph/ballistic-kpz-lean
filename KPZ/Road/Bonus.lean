module

public import KPZ.Road.Route
public import KPZ.Road.Bit

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

variable {Λ n : ℕ} {p : Point} {ω : Inputs} {x y i j : ℤ} {X : ℤ → ℤ}

theorem travel_as_reward (Λ : ℕ) (z : Environment) (X : ℤ → ℤ)
    (h : ∀ i, |X (i+1)-X i| ≤ 1) (j : ℤ) (n : ℕ) :
    ∃ u : Word n, X j+offset u = X (j+n) ∧
      travel Λ z X j n = v Λ*(tau Λ:ℝ)*n - reward Λ (Penalty.window z j n) (X j) u := by
  induction n generalizing j with
  | zero => exact ⟨Fin.elim0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih (j+1)
    let a := direction (X j) (X (j+1))
    have ha : a.dest (X j) = X (j+1) := direction_dest (h j)
    refine ⟨Fin.cons a u,?_,?_⟩
    · rw [offset_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero,ha,hu]
      congr 1
      omega
    · conv_lhs => rw [Nat.add_comm n 1,travel_add,Nat.cast_one,he]
      rw [reward_succ,Fin.cons_zero,Fin.tail_cons,ha,window_tail,
        show Penalty.window z j (n+1) 0 = z j by simp [Penalty.window]]
      simp only [travel,Finset.sum_range_one,Nat.cast_zero,add_zero,stepCost,cost,
        Nat.cast_succ,a]
      ring

theorem gain_cost_le (Λ : ℕ) (z : Environment) (X : ℤ → ℤ)
    (h : ∀ i, |X (i+1)-X i| ≤ 1) (j : ℤ) (n : ℕ) :
    v Λ*(tau Λ:ℝ)*n - gain Λ (Penalty.window z j n) (X j) (X (j+n)) ≤
      travel Λ z X j n := by
  obtain ⟨u,hu,he⟩ := travel_as_reward Λ z X h j n
  rw [he,sub_le_sub_iff_left]
  exact reward_le_gain _ _ hu

theorem stepCost_setBit (Λ : ℕ) (ω : Inputs) (hne : (i,x) ≠ p) (y : ℤ) :
    stepCost Λ (setBit p true ω).1 i x y = stepCost Λ ω.1 i x y := by
  simp [stepCost,cost,pay,setBit,hne]

theorem stepCost_bonus (hΛ : 0 < Λ) (h : ω.1 i x = false) (y : ℤ) :
    stepCost Λ (setBit (i,x) true ω).1 i x y + 1 ≤ stepCost Λ ω.1 i x y := by
  unfold stepCost cost pay
  have hp : 1 ≤ (Λ:ℝ) := by exact_mod_cast hΛ
  cases direction x y <;> simp [h,setBit,Move.reward] <;> linarith

theorem travel_bonus (hΛ : 0 < Λ) (hj : j ≤ i) (hj' : i < j+n)
    (h : ω.1 i (X i) = false) :
    travel Λ (setBit (i,X i) true ω).1 X j n + 1 ≤ travel Λ ω.1 X j n := by
  let k := (i-j).toNat
  have hk : k ∈ Finset.range n := Finset.mem_range.mpr (by unfold k; omega)
  have he : j+k = i := by unfold k; omega
  unfold travel
  rw [← Finset.sum_erase_add _ _ hk,← Finset.sum_erase_add (Finset.range n)
    (fun t : ℕ => stepCost Λ ω.1 (j+t) (X (j+t)) (X (j+t+1))) hk,add_assoc,he]
  apply add_le_add _ (stepCost_bonus hΛ h _)
  apply le_of_eq
  refine Finset.sum_congr rfl fun t ht => stepCost_setBit _ _ ?_ _
  have hn := (Finset.mem_erase.mp ht).1
  exact fun h' => hn (by have := congrArg Prod.fst h'; simp only at this; omega)

theorem window_setBit (p : Point) (ω : Inputs) (j : ℤ) (n : ℕ) :
    Penalty.window ω.1 j n ≤ Penalty.window (setBit p true ω).1 j n := by
  intro a x
  simp only [Penalty.window,setBit]
  split <;> simp

end
end KPZ.Road
