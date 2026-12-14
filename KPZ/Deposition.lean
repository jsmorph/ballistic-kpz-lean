module

public import KPZ.Paths
public import Mathlib.Algebra.Order.Monoid.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace KPZ

variable {α : Type*} [LinearOrder α] [AddCommMonoid α]

def deposit (δ : α) (h : Int → α) (i j : Int) : α :=
  if i = j then max (max (h (j-1)) (h j + δ)) (h (j+1)) else h j

def evolve (δ : α) (h : Int → α) (rings : List Int) : Int → α :=
  rings.foldl (deposit δ) h

variable (δ : α) (f : Int → α) {x y : Int} {r s : List Int} {w : List Move}

theorem evolve_append (r s : List Int) :
    evolve δ f (r ++ s) = evolve δ (evolve δ f r) s := List.foldl_append

theorem evolve_last (i : Int) (r : List Int) :
    evolve δ f (r ++ [i]) = deposit δ (evolve δ f r) i := by
  rw [evolve_append]; rfl

variable [AddRightMono α]

theorem Path.le_height (p : Path r x w) :
    f (endpoint x w) + score w • δ ≤ evolve δ f r.reverse x := by
  induction p with
  | nil => simp [endpoint, score, evolve]
  | skip ne _ ih => simpa only [List.reverse_cons, evolve_last, deposit, ite_eq_right ne] using ih
  | @act i r w a _ ih =>
    rw [List.reverse_cons, evolve_last, deposit, ite_eq_left rfl]
    cases a with
    | stay =>
      simp only [endpoint, Move.dest, score, Move.reward, add_nsmul, one_nsmul,
        add_comm δ, ← add_assoc]
      exact le_trans (add_le_add_left ih δ) (le_trans (le_max_right _ _) (le_max_left _ _))
    | left =>
      simp only [endpoint, Move.dest, score, Move.reward, Nat.zero_add]
      exact le_trans ih (le_trans (le_max_left _ _) (le_max_left _ _))
    | right =>
      simp only [endpoint, Move.dest, score, Move.reward, Nat.zero_add]
      exact le_trans ih (le_max_right _ _)

omit [AddRightMono α] in
theorem height_attained (r : List Int) (x : Int) :
    ∃ w, Path r x w ∧ evolve δ f r.reverse x = f (endpoint x w) + score w • δ := by
  induction r generalizing x with
  | nil => exact ⟨[],.nil _,by simp [endpoint,score,evolve]⟩
  | cons i r ih =>
    rw [List.reverse_cons, evolve_last, deposit]
    split
    next e =>
      subst i
      let u := evolve δ f r.reverse
      rcases max_choice (max (u (x-1)) (u x + δ)) (u (x+1)) with h|h
      · rw [h]
        rcases max_choice (u (x-1)) (u x + δ) with k|k
        · obtain ⟨w,p,hw⟩ := ih (x-1)
          exact ⟨.left :: w,.act .left p, by rw [k]; simpa [endpoint,score,Move.dest,Move.reward] using hw⟩
        · obtain ⟨w,p,hw⟩ := ih x
          refine ⟨.stay :: w,.act .stay p,?_⟩
          rw [k]
          unfold u
          rw [hw]
          simp only [endpoint, score, Move.dest, Move.reward, add_nsmul, one_nsmul,
            add_assoc, add_comm δ]
      · obtain ⟨w,p,hw⟩ := ih (x+1)
        exact ⟨.right :: w,.act .right p, by rw [h]; simpa [endpoint,score,Move.dest,Move.reward] using hw⟩
    next e =>
      obtain ⟨w,p,hw⟩ := ih x
      exact ⟨w,.skip e p,hw⟩

theorem variational (r : List Int) (x : Int) :
    IsGreatest {v | ∃ w, Path r x w ∧ v = f (endpoint x w) + score w • δ}
      (evolve δ f r.reverse x) := by
  refine ⟨height_attained δ f r x, ?_⟩
  rintro _ ⟨w,p,rfl⟩
  exact p.le_height δ f

end KPZ
