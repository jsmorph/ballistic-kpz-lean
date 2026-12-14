module

public import KPZ.Junction.Arms

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

theorem distance_symm (z y : Point) : Lattice.distance z y = Lattice.distance y z := by
  simp only [Lattice.distance]
  omega

theorem distance_add {z x y : Point} {R D : ℕ}
    (h : Lattice.distance z x ≤ R) (k : Lattice.distance x y ≤ D) :
    Lattice.distance z y ≤ R+D := by
  rw [distance_bounds,abs_le,abs_le] at h k ⊢
  omega

namespace Setup

variable (c : Setup) {s : Bool} {z y : Point} {P : ℕ} {ω : Inputs} {u v : Vertex}

def column (u : Vertex) := (cell u).2 / c.f.drift

def tile (u : Vertex) : Point := (c.row u,c.column u)

theorem layer_range (u : Vertex) :
    c.row u*c.f.layers ≤ (cell u).1 ∧ (cell u).1 < (c.row u+1)*c.f.layers := by
  have h₁ := c.row_lower u
  have h₂ := c.row_upper u
  rw [mul_left_comm] at h₁ h₂
  cases u <;> simp only [cell,Vertex.height] at h₁ h₂ ⊢ <;> omega

theorem site_range (u : Vertex) :
    c.column u*c.f.drift ≤ (cell u).2 ∧ (cell u).2 < (c.column u+1)*c.f.drift :=
  ⟨Int.ediv_mul_le _ c.drift.ne',Int.lt_ediv_add_one_mul_self _ c.drift⟩

theorem cell_tile (u : Vertex) : cell u ∈ box c.f (c.base (c.tile u)) 1 := by
  have hx := c.layer_range u
  have hy := c.site_range u
  simp only [add_mul,one_mul] at hx hy
  simp only [base,tile,box,Set.mem_ofPred_eq,Nat.cast_one,one_mul,abs_le]
  omega

theorem tile_translate (u : Vertex) (b : Point) :
    c.tile (u.shift (c.base b)) = c.tile u + b := by
  refine Prod.ext (c.row_shift _ _) ?_
  have he : (cell (u.shift (c.base b))).2 = (cell u).2 + b.2*c.f.drift := by
    cases u <;> rfl
  simp only [tile,column,he,Prod.snd_add,Int.add_mul_ediv_right _ _ c.drift.ne']

theorem row_site (j x : ℤ) : c.row (.site (j*c.f.layers) x) = j := by
  rw [row,Vertex.height,mul_left_comm]
  exact Int.mul_ediv_cancel _ c.denom_pos.ne'

theorem column_site (j x : ℤ) : c.column (.site j (x*c.f.drift)) = x :=
  Int.mul_ediv_cancel _ c.drift.ne'

theorem on_column (h : c.On s z ω u) :
    |c.column u - (advance s z (c.row u-z.1)).2| ≤ 4 := by
  have hm := ((c.on_iff _ _ _ _).mp h).cell_mem c.scale
  exact (distance_bounds.mp (c.base_near.mp (box_add hm (box_symm (c.cell_tile _))))).2

theorem on_distance (h : c.On s z ω u) :
    |c.column u-z.2| ≤ |c.row u-z.1|+4 := by
  have hc := c.on_column h
  cases s <;> simp only [advance,orient,mirror,ite_true,ite_false,Bool.false_eq_true,Prod.snd_add,
    abs_eq_max_neg] at hc ⊢ <;> omega

theorem on_span (hu : c.On s z ω u) (hv : c.On s z ω v) :
    |c.column v - c.column u| ≤ |c.row v - c.row u|+8 := by
  have hx := c.on_column hu
  have hy := c.on_column hv
  cases s <;> simp only [advance,orient,mirror,ite_true,ite_false,Bool.false_eq_true,Prod.snd_add,
    abs_eq_max_neg] at hx hy ⊢ <;> omega

theorem node_distance (P : ℕ) (z : Point) (ω : Inputs) :
    Lattice.distance z (c.tile (c.node P z ω)) ≤ 31007 :=
  c.base_near.mp (box_add (c.node_near P z ω) (box_symm (c.cell_tile _)))

theorem node_column (P : ℕ) (z : Point) (ω : Inputs) :
    |c.column (c.node P z ω)-z.2| ≤ 31007 :=
  (distance_bounds.mp (c.node_distance P z ω)).2

theorem arm_near (h : c.Arm P z s ω u) :
    Lattice.distance z (c.tile u) ≤ P+15504 := by
  have hx := c.on_distance h.1
  rw [c.selected_time] at hx
  have hy := c.selected_space s z P ω
  have ht := h.2
  rw [distance_bounds,tile]
  simp only [abs_eq_max_neg] at hx hy ht ⊢
  omega

theorem crossing_between (hu : c.On false z ω u) (hv : c.On true y ω v)
    (h : |c.column v-c.column u|+16 ≤ c.row v-c.row u) :
    c.row u < c.row (c.meet z y ω) ∧ c.row (c.meet z y ω) < c.row v := by
  have hx := c.on_column hu
  have hy := c.on_column hv
  have hm := c.crossing_row (c.meet_spec z y ω)
  simp only [advance,orient,mirror,ite_true,ite_false,Bool.false_eq_true,Prod.snd_add,
    abs_eq_max_neg,axis] at hx hy h hm
  omega

theorem crossing_between_rev (hu : c.On true z ω u) (hv : c.On false y ω v)
    (h : |c.column v-c.column u|+16 ≤ c.row v-c.row u) :
    c.row u < c.row (c.meet y z ω) ∧ c.row (c.meet y z ω) < c.row v := by
  have hx := c.on_column hu
  have hy := c.on_column hv
  have hm := c.crossing_row (c.meet_spec y z ω)
  simp only [advance,orient,mirror,ite_true,ite_false,Bool.false_eq_true,Prod.snd_add,
    abs_eq_max_neg,axis] at hx hy h hm
  omega

theorem cross (hu : c.On s z ω u) (hv : c.On (!s) y ω v)
    (h : |c.column v-c.column u|+16 ≤ c.row v-c.row u) :
    ∃ w, c.On s z ω w ∧ c.On (!s) y ω w ∧ c.row u < c.row w ∧ c.row w < c.row v := by
  cases s
  · exact ⟨_,(c.meet_spec z y ω).1,(c.meet_spec z y ω).2,c.crossing_between hu hv h⟩
  exact ⟨_,(c.meet_spec y z ω).2,(c.meet_spec y z ω).1,c.crossing_between_rev hu hv h⟩

end Setup

end
end KPZ.Junction
