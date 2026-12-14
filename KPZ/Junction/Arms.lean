module

public import KPZ.Junction.Mean

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

namespace Setup

variable (c : Setup) {s : Bool} {z y : Point} {P : ℕ} {ω : Inputs} {u v : Vertex}

def Arm (P : ℕ) (z : Point) (s : Bool) (ω : Inputs) (u : Vertex) : Prop :=
  c.On s (c.selected s z P ω) ω u ∧ |c.row u-z.1| < (P:ℤ)

def cut (P : ℕ) (z : Point) (s : Bool) (u : Vertex) (ω : Inputs) :=
  c.mark s (c.selected s z P ω) u ω

def Available (P : ℕ) (z : Point) (ω : Inputs) (a : Marked) : Prop :=
  a = c.junction P z ω ∨ ∃ s,
    c.On s (c.selected s z P ω) ω a.point ∧ 3*|c.row a.point-z.1| ≤ (P:ℤ) ∧
      a = c.cut P z s a.point ω

theorem bill_total (s : Bool) (z : Point) (P : ℕ) (ω : Inputs) :
    expense c.Λ c.r (c.label s) (c.base z) P ω / c.β ≤ c.total s z P ω := by
  apply div_le_div_of_nonneg_right _ c.positive.le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [payment,c.base_advance]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => c.toll_nonneg _ _ _ _)

theorem transverse_payment (s : Bool) (z y : Point) (ω : Inputs)
    (h : Lattice.distance z y ≤ 6) :
    switchCost c.Λ c.r (c.label s) (c.base z) (c.label (!s)) (c.base y) ω ≤ c.payment s z ω := by
  obtain ⟨p,hp,rfl⟩ := neighbor_offset s h
  apply le_trans _ (le_add_of_nonneg_left (abs_nonneg _))
  exact Finset.single_le_sum (f := fun p => c.toll s z p ω) (fun _ _ => c.toll_nonneg _ _ _ _) hp

theorem payment_total {i : ℤ} (s : Bool) (z : Point) (ω : Inputs) (hi : i ∈ marks P) :
    c.payment s (advance s z i) ω / c.β ≤ c.total s z P ω :=
  div_le_div_of_nonneg_right
    (Finset.single_le_sum (f := fun j => c.payment s (advance s z j) ω)
      (fun _ _ => c.payment_nonneg _ _ _) hi) c.positive.le

theorem switch_total (hu : c.On s z ω u) (hv : c.On (!s) y ω u)
    (ha : |c.row u-z.1| ≤ (P:ℤ)) :
    |c.value s z u ω-c.value (!s) y u ω| ≤ c.total s z P ω := by
  have hx := (c.on_iff _ _ _ _).mp hu
  have hy := (c.on_iff _ _ _ _).mp hv
  have hb := c.base_near.mp (meeting_near c.scale hx hy)
  have hp := (switch_le c.scale c.Λ c.r hx hy).trans (c.transverse_payment _ _ _ _ hb)
  rw [value,value,← sub_div,abs_div,abs_of_pos c.positive,localValue,localValue,
    c.index_eq,c.index_eq,← c.base_advance,← c.base_advance]
  exact (div_le_div_of_nonneg_right hp c.positive.le).trans
    (c.payment_total _ _ _ (mem_marks.mpr ha))

theorem switch_arm (hu : c.Arm P z s ω u) (hv : c.On (!s) y ω u) :
    |(c.cut P z s u ω).value - c.value (!s) y u ω| ≤ c.light P z ω :=
  (c.switch_total hu.1 hv (by rw [c.selected_time]; exact hu.2.le :
    |c.row u - (c.selected s z P ω).1| ≤ (P:ℤ))).trans (c.low_le_light _ _ _ _)

theorem along_total (hu : c.On s z ω u) (hv : c.On s z ω v) (he : u.height ≤ v.height)
    (ha : |c.row u-z.1| < (P:ℤ)) (hb : |c.row v-z.1| < (P:ℤ)) :
    ∃ q p, c.Follows ω (c.mark s z u ω) (c.mark s z v ω) q p ∧
      |q| ≤ elapsed c.f u v * c.total s z P ω ∧ ∀ w ∈ u::p, c.On s z ω w := by
  obtain ⟨t,⟨r,p,hr,ht,hp⟩,hq⟩ := linear_window c.layers c.Λ c.r hu hv he
    (c.window_of_row ha) (c.window_of_row hb)
  refine ⟨_,p,⟨r,hr,rfl⟩,?_,hp⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (c.bill_total s z P ω) (elapsed_nonneg he))
  rw [cost,corrected,mark,mark]
  simp only [value,ht,← sub_div,← add_div,abs_div,abs_of_pos c.positive,mul_div_assoc']
  exact div_le_div_of_nonneg_right hq c.positive.le

theorem along_arm (hu : c.Arm P z s ω u) (hv : c.Arm P z s ω v) (he : u.height ≤ v.height) :
    ∃ q p, c.Follows ω (c.cut P z s u ω) (c.cut P z s v ω) q p ∧
      |q| ≤ elapsed c.f u v * c.light P z ω ∧ ∀ w ∈ u::p, c.Arm P z s ω w := by
  obtain ⟨q,p,hq,hq',hp⟩ := c.along_total hu.1 hv.1 he
    (by rw [c.selected_time]; exact hu.2 : |c.row u-(c.selected s z P ω).1| < (P:ℤ))
    (by rw [c.selected_time]; exact hv.2)
  refine ⟨q,p,hq,hq'.trans (mul_le_mul_of_nonneg_left (c.low_le_light _ _ _ _)
    (elapsed_nonneg he)),fun w hw => ⟨hp w hw,?_⟩⟩
  obtain ⟨hw₁,hw₂⟩ := hq.between hw
  have hx : c.row u ≤ c.row w := c.row_mono hw₁
  have hy : c.row w ≤ c.row v := c.row_mono hw₂
  have h₁ := abs_lt.mp hu.2
  have h₂ := abs_lt.mp hv.2
  rw [abs_lt]
  omega

theorem node_arm (hp : 15503 < P) (z : Point) (s : Bool) (ω : Inputs) :
    c.Arm P z s ω (c.node P z ω) :=
  ⟨c.node_on _ _ _ _,(c.node_row _ _ _).trans_lt (by omega)⟩

theorem node_change (hp : 15503 < P) (z : Point) (s : Bool) (ω : Inputs) :
    |c.nodeValue P z ω - (c.cut P z s (c.node P z ω) ω).value| ≤ c.light P z ω / 2 := by
  have h : |c.endValue P z false ω-c.endValue P z true ω| ≤ c.light P z ω :=
    c.switch_arm (c.node_arm hp z false ω) (c.node_on _ _ _ _)
  change |c.nodeValue P z ω-c.endValue P z s ω| ≤ _
  rw [nodeValue,abs_le]
  rw [abs_le] at h
  cases s <;> constructor <;> linarith

end Setup

end
end KPZ.Junction
