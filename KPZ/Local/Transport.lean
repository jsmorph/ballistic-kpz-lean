module

public import KPZ.Local.Interpolation

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Vertex

variable {f : Frame}

namespace Label

theorem site_translate (l : Label f) (a b : Point) (ω : Inputs) (i : ℤ) :
    (l.route (a+b)).site ω (i+b.1) = (l.route a).site (shift b ω) i + b.2 := by
  simp only [route,Rule.atPoint,Prod.fst_add,Prod.snd_add,shift_shift,add_assoc,add_sub_add_right_eq_sub]

theorem through_translate (l : Label f) (a b : Point) (ω : Inputs) (u : Vertex) :
    Through ((l.route (a+b)).site ω) (u.shift b) ↔ Through ((l.route a).site (shift b ω)) u := by
  cases u with
  | site => simp [Vertex.shift,Through,l.site_translate]
  | mid j x =>
    simp only [Vertex.shift,Through,add_right_comm j b.1 1,l.site_translate]
    omega

theorem through_reflect (l : Label f) (a : Point) (ω : Inputs) (u : Vertex) :
    Through ((l.flip.route (mirror a)).site (Road.flip ω)) u.flip ↔ Through ((l.route a).site ω) u := by
  cases u <;> simp only [Vertex.flip,Through,route,l.site_flip] <;> omega

theorem visits_translate (l : Label f) (a b : Point) (ω : Inputs) (u : Vertex) :
    l.Visits (a+b) ω (u.shift b) ↔ l.Visits a (shift b ω) u := by
  rw [Visits,Visits,l.through_translate]
  have he : (u.shift b).height = u.height+2*b.1 := by
    cases u <;> simp only [Vertex.shift,Vertex.height] <;> omega
  rw [he,Prod.fst_add]
  apply and_congr_right
  intro
  omega

theorem visits_reflect (l : Label f) (a : Point) (ω : Inputs) (u : Vertex) :
    l.flip.Visits (mirror a) (Road.flip ω) u.flip ↔ l.Visits a ω u := by
  rw [Visits,Visits,l.through_reflect,show u.flip.height = u.height by cases u <;> rfl]
  rfl

theorem charge_translate (l : Label f) (Λ : ℕ) (a b : Point) (ω : Inputs) (n : ℕ) :
    (l.route (a+b)).charge Λ (a+b).1 n ω = (l.route a).charge Λ a.1 n (shift b ω) := by
  simp only [route,Rule.atPoint_charge,shift_shift,sub_self]

theorem charge_reflect (l : Label f) (Λ : ℕ) (a : Point) (ω : Inputs) (n : ℕ) :
    (l.flip.route (mirror a)).charge Λ (mirror a).1 n (Road.flip ω) =
      (l.route a).charge Λ a.1 n ω := by
  unfold route Route.charge travel
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [l.site_flip,l.site_flip,show (Road.flip ω).1 = reflect ω.1 by rfl,stepCost_reflect,
    neg_neg,neg_neg]
  rfl

end Label

theorem bill_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a b : Point) (ω : Inputs) :
    bill Λ r l (a+b) ω = bill Λ r l a (shift b ω) := by
  rw [bill,bill,l.next_shift,l.charge_translate,G_translate,G_translate]

theorem bill_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :
    bill Λ r l.flip (mirror a) (flip ω) = bill Λ r l a ω := by
  rw [bill,bill,l.next_flip,l.charge_reflect,G_reflect,G_reflect]

theorem GAt_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a b : Point) (u : Vertex) (ω : Inputs) :
    GAt Λ r l (a+b) (u.shift b) ω = GAt Λ r l a u (shift b ω) := by
  have he : (u.shift b).height = u.height+2*b.1 := by
    cases u <;> simp only [Vertex.shift,Vertex.height] <;> omega
  have ht : after (u.shift b) = after u+b.1 := by
    cases u <;> simp only [Vertex.shift,after]
    omega
  have ho : overhead Λ (u.shift b) = overhead Λ u := by cases u <;> rfl
  have hf : fraction f (a+b) (u.shift b) = fraction f a u := by
    simp only [fraction,he,Prod.fst_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  have hq := l.charge_translate Λ a b ω (after u-a.1).toNat
  unfold Route.charge at hq
  rw [GAt,GAt,bill_translate,G_translate,hf,toVertex,toVertex,ht,Prod.fst_add,
    add_sub_add_right_eq_sub,ho]
  rw [Prod.fst_add] at hq
  rw [hq]

theorem GAt_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (u : Vertex) (ω : Inputs) :
    GAt Λ r l.flip (mirror a) u.flip (flip ω) = GAt Λ r l a u ω := by
  have ht : after u.flip = after u := by cases u <;> rfl
  have ho : overhead Λ u.flip = overhead Λ u := by cases u <;> rfl
  have hf : fraction f (mirror a) u.flip = fraction f a u := by
    rw [fraction,fraction,show u.flip.height = u.height by cases u <;> rfl]
    rfl
  have hq := l.charge_reflect Λ a ω (after u-a.1).toNat
  unfold Route.charge at hq
  rw [GAt,GAt,bill_reflect,G_reflect,hf,toVertex,toVertex,ht,ho]
  change _ + (travel _ _ _ _ (after u-a.1).toNat - _) - _ = _
  rw [hq]

end
end KPZ.Local
