module

public import KPZ.Response.RefinedReads

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {A B : Box} {y : Input} {s t : ℝ}

private theorem atom_restrict (h : A ⊆ B) {m : ℤ} {n : ℕ} {j : Fin (2^n)}
    (hs : Sparse (cell y m B n j)) :
    restrict A (atom B (cell y m B n j)) = atom A (cell y m A n j) := by
  by_cases ha : ∃ i, cell y m A n j i ≠ 0
  · let i : B := ⟨ha.choose.val,h ha.choose.property⟩
    have hi : cell y m B n j i ≠ 0 := ha.choose_spec
    have hb : ∃ k, cell y m B n j k ≠ 0 := ⟨i,hi⟩
    have he := (hs i hi).2 hb.choose hb.choose_spec
    rw [atom,atom,dite_eq_left ha,dite_eq_left hb,he]
    simp [i,restrict]
  rw [atom,atom,dite_eq_right ha]
  split
  next hb =>
    have hi : hb.choose.val ∉ A := fun h' => ha ⟨⟨hb.choose.val,h'⟩,hb.choose_spec⟩
    simp [restrict,hi]
  rfl

private theorem restrict_ofFn {n : ℕ} {f g : Fin n → History}
    (h : ∀ i, restrict A (f i) = g i) :
    restrict A (List.ofFn f).flatten = (List.ofFn g).flatten := by
  rw [restrict,List.filter_flatten,List.map_ofFn]
  exact congrArg (fun k => (List.ofFn k).flatten) (funext h)

private theorem Regular.unit_restrict (hy : Regular y) (h : A ⊆ B) (s t : ℝ) (m : ℤ) :
    restrict A (unit y s t m B) = unit y s t m A := by
  obtain ⟨n,h₁,h₂,hs⟩ := ((hy.stabilizes s t m B).and
    ((hy.stabilizes s t m A).and (hy.sparse m B))).exists
  rw [← h₁,← h₂,approximation,approximation]
  apply restrict_ofFn
  intro j
  rw [piece,piece]
  split
  · exact atom_restrict h (hs j)
  rfl

theorem Regular.consistent (hy : Regular y) (s t : ℝ) : Consistent (read y s t) := by
  intro A B h
  rw [read,read]
  split
  · exact restrict_ofFn fun _ => hy.unit_restrict h s t _
  rfl

end Coordinates

end Response

end
end KPZ
