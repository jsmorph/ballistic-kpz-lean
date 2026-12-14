module

public import KPZ.Words
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace KPZ

variable {M : Type*} [AddCommMonoid M] {A B : Box}

private def step (B : Box) (g : ℤ → History) : AddMonoid.End (History → M) where
  toFun f r := ∑ i ∈ B, f (r ++ g i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

private theorem step_pow (B : Box) (g : History → History) (e : g [] = [])
    (h : ∀ i r, g (i :: r) = g [i] ++ g r) (f : History → M) (n : ℕ) (u : History) :
    ((step B (fun i => g [i])) ^ n) f u = ∑ r ∈ words B n, f (u ++ g r) := by
  induction n generalizing u with
  | zero => simp [words,e]
  | succ n ih =>
    rw [pow_succ', words_sum_succ]
    change ∑ i ∈ B, (step B (fun j => g [j]) ^ n) f (u ++ g [i]) = _
    simp only [ih, List.append_assoc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    rw [h i r]

private theorem step_restrict (h : A ⊆ B) :
    step (M := M) B (fun i => restrict A [i]) =
    step A (fun i => [i]) + ((B \ A).card : AddMonoid.End (History → M)) := by
  ext f u
  change ∑ i ∈ B, f (u ++ restrict A [i]) = (∑ i ∈ A, f (u ++ [i])) + (B \ A).card • f u
  rw [← Finset.sum_sdiff h, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [restrict_cons,hi]
  · rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    simp [restrict_cons,(Finset.mem_sdiff.mp hi).2]

theorem words_sum_restrict (h : A ⊆ B) (n : ℕ) (f : History → M) :
    ∑ r ∈ words B n, f (restrict A r) =
    ∑ k ∈ Finset.range (n+1), ((B \ A).card ^ (n-k) * n.choose k) •
      ∑ r ∈ words A k, f r := by
  have hu (i : ℤ) (r : History) : restrict A (i :: r) = restrict A [i] ++ restrict A r :=
    restrict_append A [i] r
  have p := step_pow B (restrict A) rfl hu f n []
  rw [step_restrict h, (Nat.commute_cast _ _).add_pow] at p
  let ev : AddMonoid.End (History → M) →+ M :=
    { toFun := fun a => a f [], map_zero' := rfl, map_add' := fun _ _ => rfl }
  simp only [List.nil_append] at p
  change ev _ = _ at p
  rw [map_sum] at p
  rw [← p]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul]
  change (step A (fun i => [i]) ^ k) ((((B \ A).card ^ (n-k) * n.choose k : ℕ) : AddMonoid.End (History → M)) f) [] = _
  rw [AddMonoid.End.natCast_apply, map_nsmul, Pi.smul_apply]
  congr 1
  simpa using step_pow A id rfl (fun _ _ => rfl) f k []

end KPZ
