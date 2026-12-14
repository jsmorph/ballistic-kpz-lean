module

public import KPZ.Penalty.World

@[expose] public section

namespace KPZ.Lattice

open Penalty
noncomputable section

def step (x y : Point) := (y.1-x.1).natAbs + (y.2-x.2).natAbs

def length : Point → List Point → ℕ
  | _, [] => 0
  | x, y::ys => step x y + length y ys

theorem step_triangle (x y z : Point) : step x z ≤ step x y + step y z := by
  unfold step
  omega

theorem step_zero {x y : Point} (h : step x y = 0) : x = y := by
  unfold step at h
  ext <;> omega

/-- A route starting at x of length at most L can visit all the sites in S. -/
inductive Tour : Point → ℕ → Finset Point → Prop
  | empty (x L) : Tour x L ∅
  | cons {x y L l S} (h : Tour y l S) (hy : y ∉ S) (hl : step x y + l ≤ L) :
      Tour x L (insert y S)

variable {x y z : Point} {L l : ℕ} {S T : Finset Point}

theorem Tour.change_start (h : Tour y l S) (hl : step x y + l ≤ L) : Tour x L S := by
  cases h with
  | empty => exact .empty _ _
  | @cons _ z _ _ _ hz hs he => exact .cons hz hs (by have := step_triangle x y z; omega)

theorem Tour.mono (h : Tour x l S) (hl : l ≤ L) : Tour x L S :=
  h.change_start (by simpa [step] using hl)

theorem Tour.subset (h : Tour x L S) (ht : T ⊆ S) : Tour x L T := by
  induction h generalizing T with
  | empty =>
    rw [Finset.subset_empty.mp ht]
    exact .empty _ _
  | @cons x y L l S _ _ hl ih =>
    by_cases hy : y ∈ T
    · have hs : T.erase y ⊆ S := by
        intro p hp
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
        exact (Finset.mem_insert.mp (ht hm)).resolve_left hne
      exact Finset.insert_erase hy ▸ Tour.cons (ih hs) (Finset.notMem_erase _ _) hl
    apply Tour.change_start _ hl
    exact ih (fun _ hp => (Finset.mem_insert.mp (ht hp)).resolve_left (by
      rintro rfl
      exact hy hp))

theorem Tour.with_site (h : Tour y l S) (hl : step x y + l ≤ L) :
    Tour x L (insert y S) := by
  by_cases hy : y ∈ S
  · rw [Finset.insert_eq_of_mem hy]
    exact h.change_start hl
  exact .cons h hy hl

theorem tour_list (x : Point) (u : List Point) : Tour x (length x u) u.toFinset := by
  induction u generalizing x with
  | nil => exact .empty _ _
  | cons y ys ih =>
    rw [List.toFinset_cons]
    exact (ih y).with_site le_rfl

theorem Tour.near (h : Tour x L S) (hy : y ∈ S) : step x y ≤ L := by
  induction h with
  | empty => simp at hy
  | @cons x z L l S _ _ hl ih =>
    rcases Finset.mem_insert.mp hy with rfl|hs
    · omega
    specialize ih hs
    have := step_triangle x z y
    omega

theorem Tour.card (h : Tour x L S) : S.card ≤ L+1 := by
  suffices S.card ≤ L + if x ∈ S then 1 else 0 by split at this <;> omega
  induction h with
  | empty => simp
  | @cons x y L l S _ hy hl ih =>
    rw [ite_eq_right hy] at ih
    rw [Finset.card_insert_of_notMem hy]
    by_cases he : step x y = 0
    · rw [step_zero he,ite_eq_left (Finset.mem_insert_self _ _)]
      omega
    split <;> omega

end
end KPZ.Lattice
