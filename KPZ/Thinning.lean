module

public import KPZ.Words
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace KPZ

variable {M : Type*} [AddCommMonoid M] {A B : Box}

private abbrev PairFun (M : Type*) := History → History → M

private def leftStep (A : Box) : AddMonoid.End (PairFun M) where
  toFun f r s := ∑ i ∈ A, f (r ++ [i]) s
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

private def rightStep (B : Box) : AddMonoid.End (PairFun M) where
  toFun f r s := ∑ i ∈ B, f r (s ++ [i])
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

private theorem commute_steps (A B : Box) :
    Commute (leftStep (M := M) A) (rightStep B) := by
  apply AddMonoidHom.ext
  intro f
  funext r s
  exact Finset.sum_comm

private theorem left_pow (A : Box) (f : PairFun M) (n : ℕ) (u v : History) :
    (leftStep A ^ n) f u v = ∑ r ∈ words A n, f (u ++ r) v := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    rw [pow_succ', words_sum_succ]
    change ∑ i ∈ A, (leftStep A ^ n) f (u ++ [i]) v = _
    simp only [ih, List.append_assoc,List.cons_append,List.nil_append]

private theorem right_pow (B : Box) (f : PairFun M) (n : ℕ) (u v : History) :
    (rightStep B ^ n) f u v = ∑ r ∈ words B n, f u (v ++ r) := by
  induction n generalizing v with
  | zero => simp [words]
  | succ n ih =>
    rw [pow_succ', words_sum_succ]
    change ∑ i ∈ B, (rightStep B ^ n) f u (v ++ [i]) = _
    simp only [ih, List.append_assoc,List.cons_append,List.nil_append]

private theorem steps_pow (h : Disjoint A B) (f : PairFun M) (n : ℕ) (u v : History) :
    ((leftStep (M := M) A + rightStep (M := M) B) ^ n) f u v =
      ∑ r ∈ words (A ∪ B) n, f (u ++ restrict A r) (v ++ restrict B r) := by
  induction n generalizing u v with
  | zero => simp [words]
  | succ n ih =>
    rw [pow_succ',words_sum_succ,Finset.sum_union h]
    let g := ((leftStep (M := M) A + rightStep (M := M) B) ^ n) f
    change (∑ i ∈ A, g (u ++ [i]) v) + (∑ i ∈ B, g u (v ++ [i])) = _
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hj : i ∉ B := Finset.disjoint_left.mp h hi
      unfold g
      rw [ih]
      simp [restrict_cons,hi,hj]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hj : i ∉ A := Finset.disjoint_left.mp h.symm hi
      unfold g
      rw [ih]
      simp [restrict_cons,hi,hj]

theorem words_sum_disjoint (h : Disjoint A B) (n : ℕ) (f : History → History → M) :
    ∑ r ∈ words (A ∪ B) n, f (restrict A r) (restrict B r) =
      ∑ k ∈ Finset.range (n+1), n.choose k •
        ∑ r ∈ words A k, ∑ s ∈ words B (n-k), f r s := by
  let ev : AddMonoid.End (PairFun M) →+ M :=
    { toFun := fun a => a f [] [], map_zero' := rfl, map_add' := fun _ _ => rfl }
  have p := steps_pow h f n [] []
  simp only [List.nil_append] at p
  change ev ((leftStep A + rightStep B) ^ n) = _ at p
  rw [(commute_steps A B).add_pow,map_sum] at p
  rw [← p]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]
  change (leftStep A ^ k) ((rightStep B ^ (n-k))
    ((n.choose k : AddMonoid.End (PairFun M)) f)) [] [] = _
  rw [AddMonoid.End.natCast_apply, map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply]
  simp only [left_pow,right_pow,List.nil_append]

theorem words_sum_restrict (h : A ⊆ B) (n : ℕ) (f : History → M) :
    ∑ r ∈ words B n, f (restrict A r) =
    ∑ k ∈ Finset.range (n+1), ((B \ A).card ^ (n-k) * n.choose k) •
      ∑ r ∈ words A k, f r := by
  have p := words_sum_disjoint (show Disjoint A (B \ A) from
    Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha) n
    (fun r _ => f r)
  rw [Finset.union_sdiff_of_subset h] at p
  rw [p]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, mul_smul]
  simp [← Finset.smul_sum]

end KPZ
