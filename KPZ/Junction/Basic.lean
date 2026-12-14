module

public import KPZ.Local.Linear
public import KPZ.Local.Independent
public import KPZ.Lattice.Range

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

/-- Period units are one period in time and one positive drift in space. -/
structure Setup where
  Λ : ℕ
  f : Frame
  r : Rule f
  β : ℝ
  valid : 0 < Λ
  positive : 0 < β
  scale : Scale f f.drift.natAbs f.layers
  step : |f.slope| ≤ 1
  mean : r.mean Λ ≤ β

def orient (s : Bool) (p : Point) : Point := if s then mirror p else p

def advance (s : Bool) (z : Point) (i : ℤ) := z + orient s (i,i)

def offset (s : Bool) (z : Point) (i : Fin 32) := z + orient s (0,500*i.val)

@[simp] theorem orient_twice (s : Bool) (p : Point) : orient s (orient s p) = p := by
  cases s <;> simp [orient,mirror]

theorem orient_time (s : Bool) (p : Point) : (orient s p).1 = p.1 := by cases s <;> rfl

theorem orient_abs (s : Bool) (p : Point) : |(orient s p).2| = |p.2| := by
  cases s <;> simp [orient,mirror]

theorem orient_not (s : Bool) (p : Point) : orient (!s) p = mirror (orient s p) := by
  cases s <;> simp [orient,mirror]

theorem mirror_add (z b : Point) : mirror (z+b) = mirror z+mirror b := by
  ext <;> simp [mirror,add_comm]

theorem advance_translate (s : Bool) (z b : Point) (i : ℤ) :
    advance s (z+b) i = advance s z i + b := by simp [advance,add_right_comm z]

theorem advance_reflect (s : Bool) (z : Point) (i : ℤ) :
    advance (!s) (mirror z) i = mirror (advance s z i) := by rw [advance,advance,orient_not,mirror_add]

theorem offset_translate (s : Bool) (z b : Point) (i : Fin 32) :
    offset s (z+b) i = offset s z i + b := by simp [offset,add_right_comm z]

theorem offset_reflect (s : Bool) (z : Point) (i : Fin 32) :
    offset (!s) (mirror z) i = mirror (offset s z i) := by rw [offset,offset,orient_not,mirror_add]

theorem offset_time (s : Bool) (z : Point) (i : Fin 32) : (offset s z i).1 = z.1 := by
  simp [offset,orient_time]

theorem offset_space (s : Bool) (z : Point) (i : Fin 32) :
    |(offset s z i).2-z.2| ≤ 15500 := by
  rw [offset,Prod.snd_add,add_sub_cancel_left,orient_abs,abs_le]
  simp only
  omega

theorem distance_bounds {x y : Point} {R : ℕ} : Lattice.distance x y ≤ R ↔
    |y.1-x.1| ≤ R ∧ |y.2-x.2| ≤ R := by
  rw [Lattice.distance,max_le_iff,abs_le,abs_le]
  omega

namespace Setup

variable (c : Setup)

def base (z : Point) : Point := (z.1*c.f.layers,z.2*c.f.drift)

def label (s : Bool) : Label c.f := ⟨c.r,s⟩

theorem label_flip (s : Bool) : c.label (!s) = (c.label s).flip := rfl

theorem layers : 0 < c.f.layers := layers_pos c.scale

theorem drift : 0 < c.f.drift := c.scale.drift

theorem base_add (z b : Point) : c.base (z+b) = c.base z + c.base b := by
  ext <;> simp [base,add_mul]

theorem base_mirror (z : Point) : c.base (mirror z) = mirror (c.base z) := by
  simp [base,mirror]

@[simp] theorem base_zero : c.base 0 = 0 := by simp [base]

theorem base_advance (s : Bool) (z : Point) (i : ℤ) :
    c.base (advance s z i) = (c.label s).anchor (c.base z) i := by
  refine Prod.ext ?_ ?_
  · rw [Label.anchor_time]
    simp [base,advance,orient_time,add_mul,add_comm]
  · rw [Label.anchor_space]
    cases s <;> simp [base,advance,orient,mirror,label,Label.frame,Frame.flip,add_mul,add_comm]

theorem base_near {x y : Point} {R : ℕ} :
    c.base y ∈ box c.f (c.base x) R ↔ Lattice.distance x y ≤ R := by
  simp only [box,Set.mem_ofPred_eq,base,← sub_mul,abs_mul,abs_of_pos c.drift,Int.abs_natCast,
    mul_le_mul_iff_left₀ (Int.natCast_pos.mpr c.layers),mul_le_mul_iff_left₀ c.drift,distance_bounds]

theorem base_offset (s : Bool) (z : Point) (i : Fin 32) :
    c.base (offset s z i) ∈ box c.f (c.base z) 15500 := by
  rw [c.base_near,distance_bounds,offset_time,sub_self,abs_zero]
  exact ⟨by norm_num,by simpa using offset_space s z i⟩

theorem base_disjoint {x y : Point} {R : ℕ} (h : 2*R < Lattice.distance x y) :
    Disjoint (box c.f (c.base x) R) (box c.f (c.base y) R) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  apply h.not_ge
  rw [two_mul,← c.base_near]
  exact box_add hp (box_symm hq)

theorem field_range {F : Point → Inputs → ℝ} {R : ℕ}
    (hu : ∀ z, Uses (box c.f (c.base z) R) (F z)) (hm : ∀ z, Measurable (F z)) :
    Lattice.RangeBound (inputs c.Λ) F (2*R) := by
  intro S hs
  apply Uses.iIndep (fun z : S => hu z.val) (fun z : S => hm z.val)
  intro x y hne
  exact c.base_disjoint (hs x.property y.property (fun he => hne (Subtype.ext he)))

theorem regions_disjoint (s : Bool) (z : Point) (P : ℕ) :
    Pairwise (fun i j => Disjoint (region (c.label s) (c.base (offset s z i)) P)
      (region (c.label s) (c.base (offset s z j)) P)) := by
  intro i j hne
  rw [region,region]
  refine Set.disjoint_iUnion_left.mpr fun k => Set.disjoint_iUnion_left.mpr fun _ =>
    Set.disjoint_iUnion_right.mpr fun l => Set.disjoint_iUnion_right.mpr fun _ => ?_
  rw [← c.base_advance,← c.base_advance]
  apply c.base_disjoint
  by_contra! h
  rw [distance_bounds,abs_le,abs_le] at h
  cases s <;> simp only [advance,offset,orient,Bool.false_eq_true,ite_false,ite_true,
    mirror,Prod.fst_add,Prod.snd_add,Nat.cast_mul,Nat.cast_ofNat] at h <;> omega

end Setup

end
end KPZ.Junction
