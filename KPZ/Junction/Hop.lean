module

public import KPZ.Junction.Join

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

structure Hop (J : ℕ) (z y : Point) : Prop where
  lower : (J:ℤ) ≤ y.1-z.1
  upper : y.1-z.1 ≤ 2*(J:ℤ)
  slack : |y.2-z.2| + 100000 ≤ y.1-z.1

variable {J P : ℕ} {z y : Point}

theorem Hop.distance (h : Hop J z y) : Lattice.distance z y ≤ 2*J := by
  rcases h with ⟨hl,hu,hs⟩
  rw [← le_sub_iff_add_le,abs_le] at hs
  rw [distance_bounds,abs_le,abs_le]
  omega

theorem Hop.clearance (h : Hop J z y) (hp : Spacing J P) {t x t' x' : ℤ}
    (ht : |t-z.1| ≤ 15503) (hx : |x-z.2| ≤ 31007)
    (ht' : |t'-y.1| ≤ 15503) (hx' : |x'-y.2| ≤ 31007) :
    |x'-x|+16 ≤ t'-t ∧ 3*(t'-t) ≤ (P:ℤ) := by
  rcases h with ⟨_,hu,hs⟩
  rcases hp with ⟨hj,hp⟩
  rw [← le_sub_iff_add_le,abs_le] at hs
  rw [abs_le] at ht hx ht' hx'
  rw [← le_sub_iff_add_le,abs_le]
  omega

namespace Setup

variable {c : Setup} {ω : Inputs} {a b d : Marked} {X Y : ℝ} {S T : Set Vertex}

/-- A connection within S with absolute corrected cost bounded by X. -/
def Linked (c : Setup) (ω : Inputs) (a b : Marked) (X : ℝ) (S : Set Vertex) : Prop :=
  ∃ q p, c.Follows ω a b q p ∧ |q| ≤ X ∧ ∀ w ∈ a.point::p, w ∈ S

def around (c : Setup) (z : Point) (R : ℕ) : Set Vertex :=
  {u | Lattice.distance z (c.tile u) ≤ R}

theorem around_mono {R D : ℕ} (h : R ≤ D) : c.around z R ⊆ c.around z D :=
  fun _ hu => (show Lattice.distance z _ ≤ R from hu).trans h

theorem around_add {R D : ℕ} (h : Lattice.distance z y ≤ R) :
    c.around y D ⊆ c.around z (R+D) := fun _ hu => distance_add h hu

theorem Linked.wait (c : Setup) (ω : Inputs) (ha : a.point ∈ S) : c.Linked ω a a 0 S :=
  ⟨0,[],Follows.wait _ _ _,abs_zero.le,by simpa using ha⟩

theorem Linked.mono (h : c.Linked ω a b X S) (hX : X ≤ Y) (hS : S ⊆ T) : c.Linked ω a b Y T := by
  obtain ⟨q,p,hq,hq',hp⟩ := h
  exact ⟨q,p,hq,hq'.trans hX,fun _ hw => hS (hp _ hw)⟩

theorem Linked.append (h : c.Linked ω a b X S) (k : c.Linked ω b d Y S) :
    c.Linked ω a d (X+Y) S := by
  obtain ⟨q,p,hq,hq',hp⟩ := h
  obtain ⟨r,t,hr,hr',ht⟩ := k
  refine ⟨_,_,hq.append hr,(abs_add_le _ _).trans (add_le_add hq' hr'),?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact hp _ List.mem_cons_self
  rcases List.mem_append.mp hw with hw|hw
  · exact hp _ (List.mem_cons_of_mem _ hw)
  · exact ht _ (List.mem_cons_of_mem _ hw)

theorem link (hs : Spacing J P) {s : Bool} (ha : c.Ready P z s ω a)
    (hb : c.Ready P y (!s) ω b)
    (hx : |c.column b.point-c.column a.point|+16 ≤ c.row b.point-c.row a.point)
    (ht : 3*(c.row b.point-c.row a.point) ≤ (P:ℤ))
    (hz : c.around z (2*P) ⊆ S) (hy : c.around y (2*P) ⊆ S) :
    c.Linked ω a b (joinBound P * (c.light P z ω+c.light P y ω)) S := by
  obtain ⟨q,p,hq,hq',hp⟩ := join ha hb (by have := hs.big; omega) hx ht
  have hh : P+15504 ≤ 2*P := by have := hs.big; omega
  refine ⟨q,p,hq,hq',fun w hw => ?_⟩
  rcases hp w hw with hw|hw
  · exact hz ((c.arm_near hw).trans hh)
  exact hy ((c.arm_near hw).trans hh)

theorem hop (c : Setup) (hs : Spacing J P) (h : Hop J z y) (ω : Inputs) :
    c.Linked ω (c.junction P z ω) (c.junction P y ω)
      (joinBound P * (c.light P z ω+c.light P y ω)) (c.around z (3*P)) := by
  have hh := h.clearance hs (c.node_row P z ω) (c.node_column P z ω)
    (c.node_row P y ω) (c.node_column P y ω)
  exact link hs (c.node_ready hs z false ω) (c.node_ready hs y true ω) hh.1 hh.2
    (around_mono (by omega)) ((around_add h.distance).trans
      (around_mono (by have := hs.wide; omega)))

theorem nearby_base (h : c.Available P y ω a) (hs : Spacing J P)
    (ht : |c.row a.point-z.1| ≤ 2*(J:ℤ)) (hx : 3*|c.column a.point-z.2| ≤ (J:ℤ)) :
    Lattice.distance z y ≤ 3*P := by
  obtain ⟨s,ha⟩ := h.ready hs
  have hh : Lattice.distance z (c.tile a.point) ≤ 2*J := by
    rw [distance_bounds,tile]
    simp only
    omega
  have hy := c.arm_near (ha.arm (by have := hs.big; omega))
  rw [distance_symm] at hy
  exact (distance_add hh hy).trans (by have := hs.big; have := hs.wide; omega)

theorem enter (hs : Spacing J P) (ha : c.Available P y ω a)
    (hl : (J:ℤ) ≤ c.row a.point-z.1) (hu : c.row a.point-z.1 ≤ 2*(J:ℤ))
    (hx : 3*|c.column a.point-z.2| ≤ (J:ℤ)) :
    c.Linked ω (c.junction P z ω) a
      (joinBound P * (c.light P z ω+c.light P y ω)) (c.around z (5*P)) := by
  obtain ⟨s,hr⟩ := ha.ready hs
  have ht := c.node_row P z ω
  have hy := c.node_column P z ω
  have hh := nearby_base ha hs (by rw [abs_le]; omega : |c.row a.point-z.1| ≤ 2*(J:ℤ)) hx
  have hr' : c.Ready P y (!(!s)) ω a := by simpa using hr
  refine link hs (c.node_ready hs z (!s) ω) hr' ?_ ?_
    (around_mono (by omega)) ((around_add hh).trans (around_mono (by omega)))
  · simp only [junction,abs_eq_max_neg] at ht hx hy ⊢
    have := hs.large
    omega
  · simp only [junction]
    rw [abs_le] at ht
    have := hs.wide
    have := hs.large
    omega

theorem leave (hs : Spacing J P) (ha : c.Available P y ω a)
    (hl : (J:ℤ) ≤ z.1-c.row a.point) (hu : z.1-c.row a.point ≤ 2*(J:ℤ))
    (hx : 3*|c.column a.point-z.2| ≤ (J:ℤ)) :
    c.Linked ω a (c.junction P z ω)
      (joinBound P * (c.light P y ω+c.light P z ω)) (c.around z (5*P)) := by
  obtain ⟨s,hr⟩ := ha.ready hs
  have ht := c.node_row P z ω
  have hy := c.node_column P z ω
  have hh := nearby_base ha hs (by rw [abs_le]; omega : |c.row a.point-z.1| ≤ 2*(J:ℤ)) hx
  refine link hs hr (c.node_ready hs z (!s) ω) ?_ ?_
    ((around_add hh).trans (around_mono (by omega))) (around_mono (by omega))
  · simp only [junction,abs_eq_max_neg] at ht hx hy ⊢
    have := hs.large
    omega
  · simp only [junction]
    rw [abs_le] at ht
    have := hs.wide
    have := hs.large
    omega

end Setup

end
end KPZ.Junction
