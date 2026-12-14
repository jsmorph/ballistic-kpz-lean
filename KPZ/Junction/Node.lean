module

public import KPZ.Junction.Crossing

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

def nodeRadius (P : ℕ) := radius (15503+P)

theorem axes_near {x y z : Point} (hx : x.1 = z.1) (hy : y.1 = z.1)
    (hx' : |x.2-z.2| ≤ 15500) (hy' : |y.2-z.2| ≤ 15500) {j : ℤ}
    (hj : |2*j-axis x y| ≤ 6) : |j-z.1| ≤ 15503 := by
  rw [axis] at hj
  rw [abs_le] at hx' hy' hj ⊢
  omega

theorem finite_cells {A : Set Point} (hA : A.Finite) : {v | cell v ∈ A}.Finite := by
  apply ((hA.image (fun p => Vertex.site p.1 p.2)).union
    (hA.image (fun p => Vertex.mid p.1 p.2))).subset
  rintro (_|_) h
  · exact Or.inl ⟨_,h,rfl⟩
  · exact Or.inr ⟨_,h,rfl⟩

namespace Setup

variable (c : Setup) {s : Bool} {P : ℕ} {z : Point} {ω : Inputs} {u : Vertex}

def node (P : ℕ) (z : Point) (ω : Inputs) :=
  c.meet (c.selected false z P ω) (c.selected true z P ω) ω

def endValue (P : ℕ) (z : Point) (s : Bool) (ω : Inputs) :=
  c.value s (c.selected s z P ω) (c.node P z ω) ω

def nodeValue (P : ℕ) (z : Point) (ω : Inputs) :=
  (c.endValue P z false ω+c.endValue P z true ω)/2

theorem node_on (P : ℕ) (z : Point) (ω : Inputs) (s : Bool) :
    c.On s (c.selected s z P ω) ω (c.node P z ω) := by
  have h := c.meet_spec (c.selected false z P ω) (c.selected true z P ω) ω
  cases s
  · exact h.1
  · exact h.2

theorem node_row (P : ℕ) (z : Point) (ω : Inputs) :
    |c.row (c.node P z ω)-z.1| ≤ 15503 :=
  axes_near (c.selected_time _ _ _ _) (c.selected_time _ _ _ _)
    (c.selected_space _ _ _ _) (c.selected_space _ _ _ _) (c.crossing_row (c.meet_spec _ _ _))

theorem node_selected_row (P : ℕ) (z : Point) (s : Bool) (ω : Inputs) :
    |c.row (c.node P z ω)-(c.selected s z P ω).1| ≤ (15503:ℕ) := by
  rw [c.selected_time]
  exact c.node_row _ _ _

theorem on_near (h : c.On s z ω u) (hp : |c.row u-z.1| ≤ (P:ℤ)) :
    cell u ∈ box c.f (c.base z) (P+3) := by
  have hx := ((c.on_iff _ _ _ _).mp h).cell_mem c.scale
  rw [c.base_advance] at hx
  exact box_add ((c.label s).anchor_near c.drift.le _ hp) hx

theorem node_near (P : ℕ) (z : Point) (ω : Inputs) :
    cell (c.node P z ω) ∈ box c.f (c.base z) 31006 :=
  box_add (c.selected_near false z P ω)
    (c.on_near (c.node_on _ _ _ _) (c.node_selected_row _ _ _ _))

theorem node_finite (P : ℕ) (z : Point) : (Set.range (c.node P z)).Finite :=
  (finite_cells (box_finite c.f (c.base z) 31006)).subset
    (Set.range_subset_iff.mpr (c.node_near _ _))

theorem node_translate (P : ℕ) (z b : Point) (ω : Inputs) :
    c.node P (z+b) ω = (c.node P z (shift (c.base b) ω)).shift (c.base b) := by
  simp only [node,c.selected_translate,c.meet_translate]

theorem node_reflect (P : ℕ) (z : Point) (ω : Inputs) :
    c.node P (mirror z) (flip ω) = (c.node P z ω).flip := by
  have h₁ := c.selected_reflect true z P ω
  have h₂ := c.selected_reflect false z P ω
  simp only [Bool.not_true,Bool.not_false] at h₁ h₂
  rw [node,node,h₁,h₂,c.meet_reflect]

theorem node_measurable (P : ℕ) (z : Point) : Measurable (c.node P z) := by
  unfold node
  exact measurable_choice (I := fun ω => (c.selected false z P ω,c.selected true z P ω))
    (F := fun p : Point × Point => c.meet p.1 p.2)
    ((c.selected_measurable false z P).prodMk (c.selected_measurable true z P))
    (fun p => c.meet_measurable p.1 p.2)

theorem node_uses (P : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (nodeRadius P)) (c.node P z) := by
  intro ω η he
  have hp : radius P ≤ nodeRadius P := by unfold nodeRadius radius; omega
  have hs (s : Bool) : c.selected s z P ω = c.selected s z P η :=
    (c.selected_uses s z P).mono (box_mono c.drift.le hp) _ _ he
  rw [node,node,← hs false,← hs true]
  refine c.meet_congr fun u hu => ?_
  have hr := axes_near (c.selected_time false z P ω) (c.selected_time true z P ω)
    (c.selected_space _ _ _ _) (c.selected_space _ _ _ _) hu
  have ht (s : Bool) : c.On s (c.selected s z P ω) ω u = c.On s (c.selected s z P ω) η u := by
    have hh : |c.row u-(c.selected s z P ω).1| ≤ ((15503:ℕ):ℤ) := by
      rw [c.selected_time]
      exact hr
    apply (c.on_in_window s hh).mono _ ω η he
    intro p hq
    exact box_mono c.drift.le (by unfold nodeRadius radius; omega :
      15500+(15503+30) ≤ nodeRadius P) (box_add (c.selected_near _ _ _ _) hq)
  rw [Meets,Meets,ht false,ht true]

theorem endValue_translate (P : ℕ) (z b : Point) (s : Bool) (ω : Inputs) :
    c.endValue P (z+b) s ω = c.endValue P z s (shift (c.base b) ω) := by
  rw [endValue,endValue,c.selected_translate,c.node_translate,c.value_translate]

theorem endValue_reflect (P : ℕ) (z : Point) (s : Bool) (ω : Inputs) :
    c.endValue P (mirror z) (!s) (flip ω) = c.endValue P z s ω := by
  rw [endValue,endValue,c.selected_reflect,c.node_reflect,c.value_reflect]

theorem nodeValue_translate (P : ℕ) (z b : Point) (ω : Inputs) :
    c.nodeValue P (z+b) ω = c.nodeValue P z (shift (c.base b) ω) := by
  simp only [nodeValue,c.endValue_translate]

theorem nodeValue_reflect (P : ℕ) (z : Point) (ω : Inputs) :
    c.nodeValue P (mirror z) (flip ω) = c.nodeValue P z ω := by
  have h₁ := c.endValue_reflect P z true ω
  have h₂ := c.endValue_reflect P z false ω
  simp only [Bool.not_true,Bool.not_false] at h₁ h₂
  rw [nodeValue,nodeValue,h₁,h₂,add_comm]

theorem endValue_measurable (P : ℕ) (z : Point) (s : Bool) : Measurable (c.endValue P z s) := by
  unfold endValue
  exact measurable_choice (I := fun ω => (c.selected s z P ω,c.node P z ω))
    (F := fun p : Point × Vertex => c.value s p.1 p.2)
    ((c.selected_measurable s z P).prodMk (c.node_measurable P z))
    (fun p => (c.value_regular s p.1 p.2).meas)

theorem nodeValue_measurable (P : ℕ) (z : Point) : Measurable (c.nodeValue P z) :=
  ((c.endValue_measurable _ _ _).add (c.endValue_measurable _ _ _)).div_const _

theorem nodeValue_bounded : ∃ M : ℝ, ∀ P z ω, |c.nodeValue P z ω| ≤ M := by
  obtain ⟨D,hD⟩ := c.value_bounded
  refine ⟨D,fun P z ω => ?_⟩
  rw [nodeValue,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num),mul_two]
  exact (abs_add_le _ _).trans (add_le_add (hD _ _ _ _ (c.node_on _ _ _ _))
    (hD _ _ _ _ (c.node_on _ _ _ _)))

theorem endValue_uses (P : ℕ) (z : Point) (s : Bool) :
    Uses (box c.f (c.base z) (nodeRadius P)) (c.endValue P z s) := by
  intro ω η he
  have hs := (c.selected_uses s z P).mono (box_mono c.drift.le
    (by unfold nodeRadius radius; omega : radius P ≤ nodeRadius P)) ω η he
  rw [endValue,endValue,← hs,← c.node_uses P z ω η he]
  apply (c.value_uses s (c.node_selected_row P z s ω)).mono _ ω η he
  intro p hp
  exact box_mono c.drift.le (by unfold nodeRadius radius; omega :
    15500+(15503+101) ≤ nodeRadius P) (box_add (c.selected_near _ _ _ _) hp)

theorem nodeValue_uses (P : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (nodeRadius P)) (c.nodeValue P z) := by
  intro ω η he
  rw [nodeValue,nodeValue,c.endValue_uses _ _ false ω η he,c.endValue_uses _ _ true ω η he]

end Setup

end
end KPZ.Junction
