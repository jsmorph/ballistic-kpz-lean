module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace KPZ

abbrev Box := Finset ℤ
abbrev History := List ℤ

def words (B : Box) : ℕ → Finset History
  | 0 => {[]}
  | n+1 => (B ×ˢ words B n).image fun p => p.1 :: p.2

variable {B C : Box} {n m : ℕ} {r : History}

@[simp] theorem mem_words : r ∈ words B n ↔ r.length = n ∧ ∀ i ∈ r, i ∈ B := by
  induction n generalizing r with
  | zero => simp [words]; aesop
  | succ n ih => cases r <;> simp [words, ih]; aesop

theorem words_sum_succ {M : Type*} [AddCommMonoid M] (B : Box) (n : ℕ) (f : History → M) :
    ∑ r ∈ words B (n+1), f r = ∑ i ∈ B, ∑ r ∈ words B n, f (i :: r) := by
  rw [words, Finset.sum_image, Finset.sum_product]
  rintro ⟨i,r⟩ _ ⟨j,s⟩ _ h
  simp_all

@[simp] theorem card_words (B : Box) (n : ℕ) : (words B n).card = B.card ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simpa [ih, pow_succ, Nat.mul_comm] using words_sum_succ B n (fun _ => (1 : ℕ))

theorem words_sum_add {M : Type*} [AddCommMonoid M] (B : Box) (n m : ℕ) (f : History → M) :
    ∑ r ∈ words B (n+m), f r =
      ∑ r ∈ words B n, ∑ s ∈ words B m, f (r ++ s) := by
  induction n generalizing f with
  | zero => simp [words]
  | succ n ih =>
    rw [Nat.succ_add, words_sum_succ, words_sum_succ]
    exact Finset.sum_congr rfl fun i _ => ih (fun r => f (i :: r))

theorem words_sum_reverse {M : Type*} [AddCommMonoid M] (B : Box) (n : ℕ) (f : History → M) :
    ∑ r ∈ words B n, f r.reverse = ∑ r ∈ words B n, f r := by
  apply Finset.sum_bij' (fun r _ => r.reverse) (fun r _ => r.reverse) <;> simp

def restrict (B : Box) (r : History) : History := r.filter (· ∈ B)

@[simp] theorem restrict_nil (B : Box) : restrict B [] = [] := rfl

theorem restrict_cons (B : Box) (i : ℤ) (r : History) :
    restrict B (i :: r) = if i ∈ B then i :: restrict B r else restrict B r := by
  simp [restrict,List.filter_cons]

@[simp] theorem restrict_append (B : Box) (r s : History) :
    restrict B (r ++ s) = restrict B r ++ restrict B s := List.filter_append r s

theorem restrict_sublist (B : Box) (r : History) : (restrict B r).Sublist r :=
  List.filter_sublist

theorem restrict_restrict (h : B ⊆ C) (r : History) :
    restrict B (restrict C r) = restrict B r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    by_cases e : i ∈ B
    · simp [restrict_cons,e,h e,ih]
    · by_cases d : i ∈ C <;> simp [restrict_cons,e,d,ih]

theorem restrict_of_mem (h : r ∈ words B n) : restrict B r = r := by
  exact List.filter_eq_self.mpr fun i hi => decide_eq_true (mem_words.mp h |>.2 i hi)

end KPZ
