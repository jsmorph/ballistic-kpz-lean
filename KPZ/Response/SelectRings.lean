module

public import KPZ.Response.ManyRings

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

variable {n m : ℕ} {x y : Input} {u : Tile → Row n}

private def parent (j : Fin (2^(m+1))) : Fin (2^m) :=
  ⟨j.val/2,(Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa only [pow_succ] using j.isLt)⟩

private theorem parent_left (k : Fin (2^m)) : parent (left k) = k := by
  apply Fin.ext
  change 2*k.val/2 = k.val
  omega

private theorem parent_right (k : Fin (2^m)) : parent (right k) = k := by
  apply Fin.ext
  change (2*k.val+1)/2 = k.val
  omega

private def refineRow (x : Input) (i : Tile) {m : ℕ} (v : Row m) : Row (m+1) := fun j =>
  min (x i (m+1) j)
    (if j.val % 2 = 0 then v (parent j) else v (parent j) - x i (m+1) (left (parent j)))

private theorem merge_refine (hx : Regular x) (i : Tile) {v : Row m} (h : v ≤ x i m) :
    merge m (refineRow x i v) = v := by
  funext k
  have he := h k
  rw [hx.merge,merge] at he
  rw [merge,refineRow,refineRow,parent_left,parent_right,
    ite_eq_left (show (left k).val % 2 = 0 by simp [left]),
    ite_eq_right (show (right k).val % 2 ≠ 0 by simp [right])]
  rw [min_eq_right (tsub_le_iff_left.mpr he)]
  omega

/-- Extend any selection at a fixed level, taking earlier rings first
within each selected bin. -/
private def select (x : Input) {n : ℕ} (u : Tile → Row n) : Input := fun i m =>
  if h : m ≤ n then
    Nat.decreasingInduction (motive := fun k _ => Row k) (fun k _ => merge k) (u i) h
  else Nat.leRecOn (motive := Row) (le_of_not_ge h) (refineRow x i) (u i)

private theorem select_same (x : Input) (u : Tile → Row n) (i : Tile) :
    select x u i n = u i := by
  rw [select,dite_eq_left le_rfl,Nat.decreasingInduction_self]

private theorem select_above (x : Input) (u : Tile → Row n) (i : Tile) (hm : n ≤ m) :
    select x u i m = Nat.leRecOn (motive := Row) hm (refineRow x i) (u i) := by
  rcases hm.eq_or_lt with rfl|h
  · rw [select_same,Nat.leRecOn_self]
  rw [select,dite_eq_right (not_le.mpr h)]

private theorem select_next (x : Input) (u : Tile → Row n) (i : Tile) (hm : n ≤ m) :
    select x u i (m+1) = refineRow x i (select x u i m) := by
  rw [select_above x u i (hm.trans (Nat.le_succ _)),select_above x u i hm,Nat.leRecOn_succ hm]

private theorem select_below (x : Input) (u : Tile → Row n) (i : Tile) (hm : m < n) :
    select x u i m = merge m (select x u i (m+1)) := by
  rw [select,select,dite_eq_left hm.le,dite_eq_left (show m+1 ≤ n from hm),
    Nat.decreasingInduction_succ_left _ _ (show m+1 ≤ n from hm)]

private theorem select_le (hx : Regular x) (hu : u ≤ level n x) : select x u ≤ x := by
  intro i m
  rcases le_total n m with h|h
  · induction h with
    | refl => rw [select_same]; exact hu i
    | @step m hm _ => rw [select_next _ _ _ hm]; exact fun _ => min_le_left _ _
  induction h using Nat.decreasingInduction with
  | self => rw [select_same]; exact hu i
  | of_succ m hm ih =>
    rw [select_below _ _ _ hm,hx.merge m i]
    exact fun k => Nat.add_le_add (ih _) (ih _)

private theorem select_regular (hx : Regular x) (hu : u ≤ level n x) : Regular (select x u) := by
  have he := select_le hx hu
  constructor
  · intro m i
    rcases lt_or_ge m n with h|h
    · exact select_below _ _ _ h
    rw [select_next _ _ _ h,merge_refine hx i (he i m)]
  · intro m B
    filter_upwards [hx.sparse m B] with n hn k
    exact (hn k).of_le (fun i => he (m,i.val) n k)

theorem remainder_regular (hx : Regular x) (hy : Regular y) (h : y ≤ x) : Regular (x-y) := by
  constructor
  · intro n i
    funext k
    simp only [Pi.sub_apply,merge]
    rw [hx.merge n i,hy.merge n i,merge,merge,tsub_add_tsub_comm (h i _ _) (h i _ _)]
  · intro m B
    filter_upwards [hx.sparse m B] with n hn k
    exact (hn k).of_le (fun i => Nat.sub_le _ _)
/-- A split of the counts at one dyadic level lifts to a split of all the rings. -/
theorem split (hx : Regular x) (hu : u ≤ level n x) :
    ∃ y z, Regular y ∧ Regular z ∧ y + z = x ∧ level n y = u := by
  have h := select_le hx hu
  have hr := select_regular hx hu
  exact ⟨select x u,x-select x u,hr,remainder_regular hx hr h,
    funext fun i => funext fun m => funext fun j => Nat.add_sub_of_le (h i m j),
    funext (select_same x u)⟩

end Rings

end Coordinates

end Response

end
end KPZ
