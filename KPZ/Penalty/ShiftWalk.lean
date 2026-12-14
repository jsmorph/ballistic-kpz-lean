module

public import KPZ.Penalty.Itinerary

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Vertex

variable {Λ : ℕ} {z : Environment} {a b : Vertex} {r : ℝ} {p : List Vertex}

@[simp] theorem Vertex.shift_zero (a : Vertex) : a.shift 0 = a := by
  cases a <;> simp [shift]

theorem Vertex.shift_add (a : Vertex) (x y : Point) :
    (a.shift x).shift y = a.shift (x+y) := by cases a <;> simp [shift,add_assoc]

theorem Vertex.shift_height (a : Vertex) (x : Point) :
    (a.shift x).height = a.height+2*x.1 := by
  cases a <;> simp only [shift,Vertex.height] <;> omega

theorem Vertex.shift_position (a : Vertex) (x : Point) :
    (a.shift x).position = a.position+2*x.2 := by
  cases a <;> simp only [shift,Vertex.position] <;> omega

theorem Vertex.flip_height (a : Vertex) : a.flip.height = a.height := by cases a <;> rfl

theorem Vertex.flip_position (a : Vertex) : a.flip.position = -a.position := by
  cases a <;> simp only [Vertex.flip,Vertex.position] <;> omega

theorem charge_shift (Λ : ℕ) (a b : Vertex) (r : ℝ) (x : Point) :
    charge Λ (a.shift x) (b.shift x) r = charge Λ a b r := by
  simp only [charge,duration,Vertex.shift_height,Int.cast_add,add_sub_add_right_eq_sub]

theorem charge_flip (Λ : ℕ) (a b : Vertex) (r : ℝ) :
    charge Λ a.flip b.flip r = charge Λ a b r := by
  rw [charge,charge,duration,duration,Vertex.flip_height,Vertex.flip_height]

theorem Arc.shift {x : Point} (h : Arc Λ (translate x z) a b r) :
    Arc Λ z (a.shift x) (b.shift x) r := by
  cases h with
  | stay j i =>
    simp only [Vertex.shift,add_right_comm j 1]
    exact .stay _ _
  | enter j i k hi =>
    exact .enter (j+x.1) (i+x.2) (k+x.2) (by omega)
  | leave j k i hi =>
    simp only [Vertex.shift,add_right_comm j 1]
    exact .leave _ _ _ (by omega)

theorem Walk.shift {x : Point} (h : Walk Λ (translate x z) a b r p) :
    Walk Λ z (a.shift x) (b.shift x) r (p.map (fun u => u.shift x)) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e.shift ih

theorem Walk.unshift (h : Walk Λ z a b r p) (x : Point) :
    Walk Λ (translate x z) (a.shift (-x)) (b.shift (-x)) r (p.map (fun u => u.shift (-x))) := by
  have he : translate (-x) (translate x z) = z := by
    funext j i
    change z (j+(-x).1+x.1) (i+(-x).2+x.2) = z j i
    simp
  exact Walk.shift (x := -x) (z := translate x z) (he.symm ▸ h)

theorem Arc.flip (h : Arc Λ z a b r) : Arc Λ (reflect z) a.flip b.flip r := by
  cases h with
  | stay j i =>
    have he : pay Λ (reflect z j) (-i) .stay = pay Λ (z j) i .stay := by
      unfold pay
      rw [show reflect z j (-i) = z j (- -i) by rfl,neg_neg]
    rw [← he]
    exact .stay _ _
  | enter j i k hi =>
    have he : pay Λ (reflect z j) (-i) .right = pay Λ (z j) i .right := by
      unfold pay
      rw [show reflect z j (-i) = z j (- -i) by rfl,neg_neg]
    rw [← he]
    exact .enter j (-i) (-k-1) (by omega)
  | leave j k i hi => exact .leave j (-k-1) (-i) (by omega)

theorem Walk.flip (h : Walk Λ z a b r p) :
    Walk Λ (reflect z) a.flip b.flip r (p.map Vertex.flip) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e.flip ih

end
end KPZ.Penalty
