module

public import KPZ.Junction.Node

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

structure Marked where
  point : Vertex
  value : ℝ

def Marked.shift (a : Marked) (b : Point) : Marked := ⟨a.point.shift b,a.value⟩

def Marked.reflect (a : Marked) : Marked := ⟨a.point.flip,a.value⟩

namespace Setup

variable (c : Setup)

def junction (P : ℕ) (z : Point) (ω : Inputs) : Marked :=
  ⟨c.node P z ω,c.nodeValue P z ω⟩

def mark (s : Bool) (z : Point) (u : Vertex) (ω : Inputs) : Marked :=
  ⟨u,c.value s z u ω⟩

def corrected (a b : Marked) (q : ℝ) := q/c.β - b.value + a.value

def cost (a b : Marked) (reward : ℝ) :=
  c.corrected a b (charge c.Λ a.point b.point reward)

def balance (a : Marked) (ω : Inputs) := correction c.Λ a.point ω.1 / c.β - a.value

def residual (P : ℕ) (z : Point) (ω : Inputs) := c.balance (c.junction P z ω) ω

def Follows (ω : Inputs) (a b : Marked) (q : ℝ) (p : List Vertex) : Prop :=
  ∃ r, Walk c.Λ ω.1 a.point b.point r p ∧ c.cost a b r = q

theorem corrected_add (a b d : Marked) (x y : ℝ) :
    c.corrected a d (x+y) = c.corrected a b x + c.corrected b d y := by
  rw [corrected,corrected,corrected,add_div]
  ring

theorem cost_add (a b d : Marked) (x y : ℝ) :
    c.cost a d (x+y) = c.cost a b x + c.cost b d y := by
  rw [cost,cost,cost,charge_append _ _ b.point,c.corrected_add a b]

theorem cost_defect (a b : Marked) (r : ℝ) (ω : Inputs) :
    c.cost a b r = defect c.Λ a.point b.point r ω.1 / c.β + (c.balance b ω - c.balance a ω) := by
  simp only [cost,corrected,defect,balance,sub_div,add_div]
  ring

theorem junction_translate (P : ℕ) (z b : Point) (ω : Inputs) :
    c.junction P (z+b) ω = (c.junction P z (shift (c.base b) ω)).shift (c.base b) := by
  rw [junction,junction,Marked.shift,c.node_translate,c.nodeValue_translate]

theorem junction_reflect (P : ℕ) (z : Point) (ω : Inputs) :
    c.junction P (mirror z) (flip ω) = (c.junction P z ω).reflect := by
  rw [junction,junction,Marked.reflect,c.node_reflect,c.nodeValue_reflect]

theorem mark_translate (s : Bool) (z b : Point) (u : Vertex) (ω : Inputs) :
    c.mark s (z+b) (u.shift (c.base b)) ω = (c.mark s z u (shift (c.base b) ω)).shift (c.base b) := by
  rw [mark,mark,Marked.shift,c.value_translate]

theorem mark_reflect (s : Bool) (z : Point) (u : Vertex) (ω : Inputs) :
    c.mark (!s) (mirror z) u.flip (flip ω) = (c.mark s z u ω).reflect := by
  rw [mark,mark,Marked.reflect,c.value_reflect]

variable {c : Setup} {ω : Inputs} {a b d : Marked} {x y : ℝ} {p q : List Vertex}

theorem Follows.wait (c : Setup) (ω : Inputs) (a : Marked) : c.Follows ω a a 0 [] :=
  ⟨0,.nil _,by simp [cost,corrected,charge,duration]⟩

theorem Follows.change (c : Setup) (ω : Inputs) (he : a.point = b.point) :
    c.Follows ω a b (a.value-b.value) [] := by
  refine ⟨0,by rw [he]; exact .nil _,?_⟩
  simp [cost,corrected,charge,duration,he,sub_eq_neg_add]

theorem Follows.append (hp : c.Follows ω a b x p) (hq : c.Follows ω b d y q) :
    c.Follows ω a d (x+y) (p++q) := by
  obtain ⟨r,hr,rfl⟩ := hp
  obtain ⟨t,ht,rfl⟩ := hq
  exact ⟨_,hr.append ht,c.cost_add a b d _ _⟩

theorem Follows.time (hp : c.Follows ω a b x p) : a.point.height ≤ b.point.height := by
  obtain ⟨_,h,_⟩ := hp
  exact h.time

theorem Follows.between (hp : c.Follows ω a b x p) {u : Vertex} (hu : u ∈ a.point::p) :
    a.point.height ≤ u.height ∧ u.height ≤ b.point.height := by
  obtain ⟨_,h,_⟩ := hp
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := h.split hu
  exact ⟨h₁.time,h₂.time⟩

theorem Follows.split (hp : c.Follows ω a b x p) (hd : d.point ∈ a.point::p) :
    ∃ p₁ p₂ x₁ x₂, p = p₁++p₂ ∧ x = x₁+x₂ ∧ c.Follows ω a d x₁ p₁ ∧ c.Follows ω d b x₂ p₂ := by
  obtain ⟨_,h,rfl⟩ := hp
  obtain ⟨p₁,p₂,x₁,x₂,hp,rfl,h₁,h₂⟩ := h.split hd
  exact ⟨p₁,p₂,_,_,hp,c.cost_add a d b _ _,⟨_,h₁,rfl⟩,⟨_,h₂,rfl⟩⟩

theorem balance_le (c : Setup) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ a b x p, c.Follows ω a b x p → c.balance b ω - c.balance a ω ≤ x := by
  filter_upwards [(Road.bits_law c.Λ).quasiMeasurePreserving.ae (defect_nonnegative c.valid)]
    with ω hw a b x p hx
  obtain ⟨r,hr,rfl⟩ := hx
  rw [c.cost_defect a b r ω]
  exact le_add_of_nonneg_left (div_nonneg (hw _ _ _ _ hr) c.positive.le)

end Setup

end
end KPZ.Junction
