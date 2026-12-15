module

public import KPZ.Response.DyadicShell

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

theorem Outside.mono {A : Set Points} {S T : Set Tile} (h : Outside S A) (ht : T ⊆ S) :
    Outside T A := fun _ _ he => h (he.mono ht)

namespace Shell

open scoped Classical

variable {D M B : ℕ} {g : Grid D M} {E : Fin D → Fin M → Set Points}

/-- Each interval test depends on just one shell.  It tests all assignments
obtained by any subset of swaps up to the current radius. -/
structure Events (g : Grid D M) (E : Fin D → Fin M → Set Points) : Prop where
  measurable : ∀ j i, MeasurableSet (E j i)
  support : ∀ j i, Outside (region j.val)ᶜ (E j i)
  invariant : ∀ j i l, i ≤ l → Invariant (g.window l).box (E j i)

namespace Grid

variable (g : Grid D M) (E : Fin D → Fin M → Set Points)

def inner (i : Fin M) := {p | ∀ j, g.close j i → p ∈ E j i}

def outer (i : Fin M) := {p | ∀ j, ¬g.close j i → p ∈ E j i}

def previous (B : ℕ) (i : Fin M) := Finset.univ.filter (fun l : Fin M => l.val+B ≤ i.val)

def protect (B : ℕ) (i : Fin M) :=
  {p | ∀ l ∈ previous B i, p ∈ E (g.low i) l ∧ p ∈ E (g.high i) l}

theorem split_tests (i : Fin M) : g.inner E i ∩ g.outer E i = all E i := by
  ext p
  exact ⟨fun h j => by_cases (h.1 j) (h.2 j),fun h => ⟨fun j _ => h j,fun j _ => h j⟩⟩

end Grid

namespace Events

theorem inner_measurable (h : Events g E) (i : Fin M) : MeasurableSet (g.inner E i) := by
  simp only [Grid.inner,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => h.measurable j i

theorem outer_measurable (h : Events g E) (i : Fin M) : MeasurableSet (g.outer E i) := by
  simp only [Grid.outer,Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => h.measurable j i

theorem protect_measurable (h : Events g E) (B : ℕ) (i : Fin M) :
    MeasurableSet (g.protect E B i) := by
  simp only [Grid.protect,Set.ofPred_forall,Set.ofPred_and]
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    (h.measurable _ l).inter (h.measurable _ l)

theorem inner_invariant (h : Events g E) {i l : Fin M} (hl : i ≤ l) :
    Invariant (g.window l).box (g.inner E i) :=
  fun p => forall_congr' fun j => forall_congr' fun _ => h.invariant j i l hl p

theorem inner_fixed (h : Events g E) (i : Fin M) : Outside (g.rows i) (g.inner E i) :=
  fun _ _ hq => forall_congr' fun j => forall_congr' fun hh =>
    (h.support j i).mono (Set.disjoint_left.mp (g.rows_far hh).symm) hq

theorem outer_fixed (h : Events g E) (i : Fin M) : Outside (g.window i).hole (g.outer E i) :=
  fun _ _ hq => forall_congr' fun j => forall_congr' fun hh =>
    (h.support j i).mono (Set.disjoint_left.mp (g.hole_disjoint hh)) hq

theorem protect_rows (h : Events g E) (B : ℕ) (i : Fin M) :
    Outside (g.rows i)ᶜ (g.protect E B i) :=
  fun _ _ hq => forall_congr' fun l => forall_congr' fun _ =>
    and_congr ((h.support (g.low i) l).mono (Set.compl_subset_compl.mpr Set.subset_union_left) hq)
      ((h.support (g.high i) l).mono (Set.compl_subset_compl.mpr Set.subset_union_right) hq)

theorem protect_fixed (h : Events g E) (B : ℕ) (i : Fin M) :
    Outside (g.window i).hole (g.protect E B i) :=
  (h.protect_rows B i).mono (Set.disjoint_left.mp (g.rows_disjoint i))

theorem protect_inner (h : Events g E) {i l : Fin M} (hl : l.val+B ≤ i.val) {p q : Points}
    (hq : SameOutside (g.rows i) p q) (hp : p ∈ g.protect E B i) (hp' : q ∈ g.protect E B i) :
    q ∈ g.inner E l ↔ p ∈ g.inner E l := by
  have hm : l ∈ Grid.previous B i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  by_cases h₀ : j = g.low i
  · subst j
    exact iff_of_true (hp' l hm).1 (hp l hm).1
  by_cases h₁ : j = g.high i
  · subst j
    exact iff_of_true (hp' l hm).2 (hp l hm).2
  have hd : Disjoint (g.rows i) (region j.val) := by
    rw [Grid.rows,Set.disjoint_union_left]
    exact ⟨regions_pairwise (fun he => h₀ (Fin.ext he.symm)),
      regions_pairwise (fun he => h₁ (Fin.ext he.symm))⟩
  exact (h.support j l).mono (Set.disjoint_left.mp hd) hq.symm

end Events
end Shell

end Coordinates

end Response

end
end KPZ
