module

public import KPZ.Junction.Light

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

instance : MeasurableSpace Vertex := ⊤
instance : MeasurableSingletonClass Vertex := ⟨fun _ => trivial⟩

theorem height_shift (u : Vertex) (a : Point) : (u.shift a).height = u.height + 2*a.1 := by
  cases u <;> simp only [Vertex.shift,Vertex.height] <;> omega

theorem height_flip (u : Vertex) : u.flip.height = u.height := by cases u <;> rfl

theorem unshift (u : Vertex) (a : Point) : (u.shift (-a)).shift a = u := by
  cases u <;> simp [Vertex.shift]

theorem unflip (u : Vertex) : u.flip.flip = u := by cases u <;> simp [Vertex.flip]

namespace Setup

variable (c : Setup) {s : Bool} {z y : Point} {ω : Inputs} {u v : Vertex} {P : ℕ}

def row (u : Vertex) := u.height / (2*(c.f.layers:ℤ))

def track (s : Bool) (z : Point) := (c.label s).route (c.base z)

def On (s : Bool) (z : Point) (ω : Inputs) (u : Vertex) : Prop :=
  Through ((c.track s z).site ω) u

def value (s : Bool) (z : Point) (u : Vertex) (ω : Inputs) :=
  localValue c.Λ c.r (c.label s) (c.base z) u ω / c.β

theorem denom_pos : 0 < 2*(c.f.layers:ℤ) := by have := c.layers; positivity

theorem row_lower (u : Vertex) : c.row u * (2*c.f.layers) ≤ u.height :=
  Int.ediv_mul_le _ c.denom_pos.ne'

theorem row_upper (u : Vertex) : u.height < (c.row u+1) * (2*c.f.layers) :=
  Int.lt_ediv_add_one_mul_self _ c.denom_pos

theorem row_mono (h : u.height ≤ v.height) : c.row u ≤ c.row v :=
  Int.ediv_le_ediv c.denom_pos h

theorem height_lt (h : c.row u < c.row v) : u.height < v.height :=
  lt_of_not_ge fun h' => h.not_ge (c.row_mono h')

theorem row_shift (u : Vertex) (z : Point) :
    c.row (u.shift (c.base z)) = c.row u + z.1 := by
  rw [row,row,height_shift,base]
  simp only
  rw [mul_left_comm]
  exact Int.add_mul_ediv_right _ _ c.denom_pos.ne'

theorem row_flip (u : Vertex) : c.row u.flip = c.row u := by rw [row,row,height_flip]

theorem index_eq (z : Point) (u : Vertex) :
    index c.f (c.base z) u = c.row u - z.1 := by
  simp only [index,base,row,mul_left_comm (2:ℤ) z.1]
  exact Int.sub_mul_ediv_right _ _ c.denom_pos.ne'

theorem window_of_row (h : |c.row u-z.1| < (P:ℤ)) : InWindow c.f (c.base z) P u := by
  rw [abs_lt] at h
  have h₁ := mul_le_mul_of_nonneg_right (show z.1-P ≤ c.row u by omega) c.denom_pos.le
  have h₂ := mul_le_mul_of_nonneg_right (show c.row u+1 ≤ z.1+P by omega) c.denom_pos.le
  have h₃ := h₁.trans (c.row_lower u)
  have h₄ := (c.row_upper u).trans_le h₂
  rw [sub_mul,mul_left_comm z.1] at h₃
  rw [add_mul,mul_left_comm z.1] at h₄
  rw [InWindow,abs_le,base]
  simp only
  omega

theorem elapsed_bound (u v : Vertex) :
    elapsed c.f u v ≤ (c.row v:ℝ)-c.row u+1 := by
  have h : (v.height:ℝ) < (c.row v+1:ℝ)*(2*c.f.layers) := by exact_mod_cast c.row_upper v
  have h' : (c.row u:ℝ)*(2*c.f.layers) ≤ u.height := by exact_mod_cast c.row_lower u
  have := c.layers
  rw [elapsed,div_le_iff₀ (by positivity)]
  linarith

theorem on_measurable (s : Bool) (z : Point) (u : Vertex) : Measurable (fun ω => c.On s z ω u) :=
  measurableSet_setOfPred.mp (through_measurable _ _)

theorem on_translate (s : Bool) (z b : Point) (ω : Inputs) (u : Vertex) :
    c.On s (z+b) ω (u.shift (c.base b)) ↔ c.On s z (shift (c.base b) ω) u := by
  rw [On,On,track,track,c.base_add,Label.through_translate]

theorem on_reflect (s : Bool) (z : Point) (ω : Inputs) (u : Vertex) :
    c.On (!s) (mirror z) (flip ω) u.flip ↔ c.On s z ω u := by
  rw [On,On,track,track,c.base_mirror,c.label_flip,Label.through_reflect]

theorem on_iff (s : Bool) (z : Point) (ω : Inputs) (u : Vertex) :
    c.On s z ω u ↔
      (c.label s).Visits (c.base (advance s z (c.row u-z.1))) ω u := by
  rw [c.base_advance,← c.index_eq]
  exact ⟨fun hu => Label.visit_index c.layers hu,fun hu =>
    ((Label.visit_iff _ _ _ _ _).mp hu).1⟩

theorem on_uses (s : Bool) (z : Point) (u : Vertex) :
    Uses (box c.f (c.base (advance s z (c.row u-z.1))) 30) (fun ω => c.On s z ω u) := by
  intro ω η he
  change c.On s z ω u = c.On s z η u
  rw [c.on_iff,c.on_iff]
  exact visits_uses c.scale _ _ _ ω η he

theorem on_in_window (s : Bool) (h : |c.row u-z.1| ≤ (P:ℤ)) :
    Uses (box c.f (c.base z) (P+30)) (fun ω => c.On s z ω u) := by
  apply (c.on_uses s z u).mono
  rw [c.base_advance]
  exact fun _ hp => box_add ((c.label s).anchor_near c.drift.le _ h) hp

theorem value_translate (s : Bool) (z b : Point) (u : Vertex) (ω : Inputs) :
    c.value s (z+b) (u.shift (c.base b)) ω = c.value s z u (shift (c.base b) ω) := by
  rw [value,value,c.base_add,localValue_translate]

theorem value_reflect (s : Bool) (z : Point) (u : Vertex) (ω : Inputs) :
    c.value (!s) (mirror z) u.flip (flip ω) = c.value s z u ω := by
  rw [value,value,c.label_flip,c.base_mirror,localValue_reflect]

theorem value_regular (s : Bool) (z : Point) (u : Vertex) : Regular c.Λ (c.value s z u) :=
  (localValue_regular _ _ _ _ _).div _

theorem value_bounded :
    ∃ M : ℝ, ∀ s z ω u, c.On s z ω u → |c.value s z u ω| ≤ M := by
  obtain ⟨D,_,hd⟩ := localValue_bounded c.scale c.Λ c.r
  refine ⟨D/c.β,fun s z ω u hu => ?_⟩
  rw [value,abs_div,abs_of_pos c.positive]
  exact div_le_div_of_nonneg_right (hd _ _ _ _ hu) c.positive.le

theorem value_uses (s : Bool) (h : |c.row u-z.1| ≤ (P:ℤ)) :
    Uses (box c.f (c.base z) (P+101)) (c.value s z u) := by
  refine ((localValue_uses c.scale c.Λ c.r (c.label s) (c.base z) u).comp (·/c.β)).mono ?_
  rw [c.index_eq]
  exact fun _ hp => box_add ((c.label s).anchor_near c.drift.le _ h) hp

end Setup

end
end KPZ.Junction
