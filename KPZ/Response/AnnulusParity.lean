module

public import KPZ.Response.AnnulusRows

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open KPZ.Response.Trials
open scoped Classical

variable {D M : ℕ} {s : Fin D → Set Tile} {d : Fin D → Fin M → ℤ}
  {E : Fin D → Fin M → Set Input} {k : ℝ}

def separateRows (E : Fin D → Fin M → Set Input) (c : ℕ) (i : Fin D) (j : Fin M) : Set Input :=
  if i.val % 2 = c then E i j else ∅

def accepts (E : Fin D → Fin M → Set Input) (j : Fin M) :=
  {y | ∀ i, y ∉ E i j}

private theorem two_parts (E : Fin D → Fin M → Set Input) (y : Input) :
    total (fun j => (accepts E j)ᶜ) y ≤
      burden (separateRows E 0) y + burden (separateRows E 1) y := by
  simp only [burden,total,Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j =>
      if y ∈ separateRows E 1 i j then (1:ℕ) else 0),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  next h =>
    have hh : ¬ ∀ i, y ∉ E i j := h
    obtain ⟨i,hi⟩ := not_forall.mp hh
    have he := not_not.mp hi
    rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with h|h
    · refine le_add_right (le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)))
      simp [separateRows,h,he]
    · refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)))
      simp [separateRows,h,he]
  next => exact Nat.zero_le _

theorem parity_bound (hk : 0 < k) (hd : ∀ i, Function.Injective (d i))
    (hs : ∀ i j, i ≠ j → i.val % 2 = j.val % 2 → Disjoint (s i) (s j))
    (hl : ∀ i j, Depends (s i) (E i j))
    (hp : ∀ i j, law.real (E i j) ≤ Shell.share (d i j) / Shell.fee k (d i j))
    (b : ℕ) (hb : 0 < b) :
    law.real (Frequent b (accepts E))ᶜ ≤ 2*exp ((D:ℝ)-k*M/(2*b)) := by
  have hh (c : ℕ) : law.real (heavy (separateRows E c) (2*b)) ≤
      exp ((D:ℝ)-k*M/(2*b)) := by
    let s' (i : Fin D) := if i.val % 2 = c then s i else ∅
    have he : Pairwise fun i j => Disjoint (s' i) (s' j) := by
      intro i j hij
      unfold s'
      split_ifs with hi hj <;> try simp
      exact hs _ _ hij (hi.trans hj.symm)
    have hf (i j) : Depends (s' i) (separateRows E c i j) := by
      unfold s' separateRows
      split
      · exact hl i j
      · exact fun _ _ _ => Iff.rfl
    have hg (i j) : law.real (separateRows E c i j) ≤
        Shell.share (d i j) / Shell.fee k (d i j) :=
      (measureReal_mono (by unfold separateRows; split <;> simp : separateRows E c i j ⊆ E i j)).trans
        (hp i j)
    simpa using row_bound hk hd he hf hg (2*b) (by omega)
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add (hh 0) (hh 1)))
  intro y hy
  change ¬ b * total (fun j => (accepts E j)ᶜ) y ≤ M at hy
  change M ≤ 2*b*burden (separateRows E 0) y ∨ M ≤ 2*b*burden (separateRows E 1) y
  have hm := Nat.mul_le_mul_left b (two_parts E y)
  rw [Nat.mul_add] at hm
  simp only [mul_assoc]
  omega

end Annulus

end Coordinates

end Response

end
end KPZ
