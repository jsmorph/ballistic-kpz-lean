module

public import KPZ.Sharp.Field

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

def slot (c : Setup) (j : ℤ) : Point := c.base (tile j 0)

def later (c : Setup) (j : ℤ) := shift (slot c j)

def slotMark (c : Setup) (m : Inputs → Marked) (j : ℤ) (ω : Inputs) :=
  (m (later c j ω)).shift (slot c j)

def corridor (g : Grid) (c : Setup) (b : ℝ) :=
  {v | |across c v-b| ≤ 20*g.s}

variable {c : Setup} {i j : ℤ} {ω η : Inputs} {R S : ℕ}

theorem slot_eq (c : Setup) (j : ℤ) :
    slot c j = (j*c.f.layers,j*c.f.drift) := by simp [slot,tile,Setup.base]

theorem slot_add (c : Setup) (i j : ℤ) : slot c (i+j) = slot c i + slot c j := by
  rw [slot,slot,slot,← c.base_add,tile_add,add_zero]

@[simp] theorem slot_zero (c : Setup) : slot c 0 = 0 := by simp [slot_eq]

theorem slot_one (c : Setup) : slot c 1 = c.f.period := by simp [slot_eq,Frame.period]

theorem later_law (c : Setup) (j : ℤ) : MeasurePreserving (later c j) (inputs c.Λ) (inputs c.Λ) :=
  shift_law _ _

@[simp] theorem later_zero (c : Setup) (ω : Inputs) : later c 0 ω = ω := by simp [later]

theorem later_add (c : Setup) (i j : ℤ) (ω : Inputs) :
    later c i (later c j ω) = later c (i+j) ω := by rw [later,later,shift_shift,← slot_add]; rfl

theorem later_mean (c : Setup) (j : ℤ) {F : Inputs → ℝ} (h : Measurable F) :
    ∫ ω, F (later c j ω) ∂inputs c.Λ = ∫ ω, F ω ∂inputs c.Λ :=
  shifted_integral h _ _

theorem shift_after (v : Vertex) (p : Point) : after (v.shift p) = after v+p.1 := by
  cases v <;> simp [Vertex.shift,after]; omega

theorem shift_overhead (Λ : ℕ) (v : Vertex) (p : Point) : overhead Λ (v.shift p) = overhead Λ v :=
  by cases v <;> rfl

@[simp] theorem slotMark_zero (c : Setup) (m : Inputs → Marked) (ω : Inputs) :
    slotMark c m 0 ω = m ω := by simp [slotMark,Marked.shift]

theorem slotMark_add (c : Setup) (m : Inputs → Marked) (i j : ℤ) (ω : Inputs) :
    slotMark c m (i+j) ω = (slotMark c m i (later c j ω)).shift (slot c j) := by
  simp only [slotMark,Marked.shift,Vertex.shift_add,later_add,slot_add]

theorem slot_time (c : Setup) (j : ℤ) (v : Vertex) :
    time c (v.shift (slot c j)) = time c v+j := by
  rw [slot,(shift_coords c j 0 v).1,Int.cast_zero,add_zero]

theorem slot_across (c : Setup) (j : ℤ) (v : Vertex) :
    across c (v.shift (slot c j)) = across c v := by
  rw [slot,shift_across,Int.cast_zero,add_zero]

theorem slot_mem (c : Setup) (h : |i| ≤ (R:ℤ)) :
    slot c i ∈ box c.f 0 R := by
  have he : slot c i ∈ box c.f (c.base 0) R := c.base_near.mpr
    (show Lattice.distance 0 (tile i 0) ≤ R by rw [distance_bounds]; simp [tile,h])
  rwa [c.base_zero] at he

theorem box_slot (c : Setup) (i : ℤ) (p : Point) (R : ℕ) :
    p+slot c i ∈ box c.f (slot c i) R ↔ p ∈ box c.f 0 R := by
  simpa using box_shift c.f 0 (slot c i) p R

theorem slot_uses {α : Type*} {F : Inputs → α} (h : Uses (box c.f 0 R) F) (i : ℤ) :
    Uses (box c.f (slot c i) R) (fun ω => F (later c i ω)) :=
  fun ω η he => h (later c i ω) (later c i η) fun p hp => he _ ((box_slot _ _ p _).mpr hp)

theorem slot_near {α : Type*} {F : Inputs → α} (h : Uses (box c.f 0 R) F)
    (hi : |i| ≤ (S:ℤ)) : Uses (box c.f 0 (S+R)) (fun ω => F (later c i ω)) :=
  (slot_uses h i).mono (fun _ hp => box_add (slot_mem c hi) hp)

theorem slot_disjoint (c : Setup) (h : (R:ℤ)+S < |i-j|) :
    Disjoint (box c.f (slot c i) R) (box c.f (slot c j) S) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have he := box_add hp (box_symm hq)
  rw [slot,slot,c.base_near,distance_bounds] at he
  have hf := he.1
  simp only [tile,add_zero,Nat.cast_add] at hf
  exact h.not_ge ((abs_sub_comm _ _).le.trans hf)

end
end KPZ.Sharp
