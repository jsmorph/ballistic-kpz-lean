module

public import KPZ.Panels.Sort
public import KPZ.Junction.Budget

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def depth (P : ℕ) := P+15506

def radius (P : ℕ) := margin (depth P+2) P

def bill (c : Setup) (P : ℕ) (z : Point) (ω : Inputs) :=
  c.saving P (radius P) z ω + 4*c.localBudget P (radius P) z ω + (P+1:ℝ)*c.light P z ω

theorem bill_nonneg (c : Setup) (P : ℕ) (z : Point) (ω : Inputs) :
    0 ≤ bill c P z ω := by
  unfold bill
  have := c.saving_nonneg P (radius P) z ω
  have := c.localBudget_nonneg P (radius P) z ω
  have := c.light_nonneg P z ω
  positivity

def Contact (c : Setup) (P : ℕ) (ω : Inputs) (a : Marked) :=
  ∃ z, c.Available P z ω a

def inside (c : Setup) (P : ℕ) (l h : ℤ) (v : Vertex) : Prop :=
  l - depth P ≤ c.column v ∧ c.column v ≤ h + depth P

structure Piece (c : Setup) (J P : ℕ) (s l h : ℤ) (ω : Inputs) where
  a : Marked
  b : Marked
  q : ℝ
  p : List Vertex
  ha : Contact c P ω a
  hb : Contact c P ω b
  path : c.Follows ω a b q p
  start : |c.row a.point-s| ≤ 4*(J:ℤ)
  finish : |c.row b.point-s| ≤ 4*(J:ℤ)
  columns : ∀ v ∈ a.point::p, inside c P l h v

variable {c : Setup} {J P : ℕ} {s l h k : ℤ} {ω : Inputs} {a b d e : Marked}

def travel (c : Setup) (a b : Marked) := |(c.column b.point:ℝ)-c.column a.point|

theorem Piece.rows (w : Piece c J P s l h ω) (v : Vertex) (hv : v ∈ w.a.point::w.p) :
    |c.row v-s| ≤ 4*(J:ℤ) := by
  obtain ⟨h₁,h₂⟩ := w.path.between hv
  have := c.row_mono h₁
  have := c.row_mono h₂
  have := abs_le.mp w.start
  have := abs_le.mp w.finish
  rw [abs_le]
  omega

theorem column_le (c : Setup) {u v : Vertex} (hu : u.position ≤ v.position+2) :
    c.column u ≤ c.column v + 1 := by
  have hr : (cell u).2 ≤ (cell v).2+1 := by
    cases u <;> cases v <;> simp only [cell,Vertex.position] at * <;> omega
  have h₁ := c.site_range u
  have h₂ := c.site_range v
  by_contra! h
  have ht := mul_le_mul_of_nonneg_right (show c.column v+2 ≤ c.column u by omega) c.drift.le
  simp only [add_mul,one_mul] at h₂ ht
  have := c.drift
  omega

theorem row_before (c : Setup) {u v : Vertex} (h : before u = before v) :
    c.row u = c.row v := by
  have he (x : Vertex) : (cell x).1 = before x := by cases x <;> rfl
  have row (x : Vertex) : c.row x = before x/c.f.layers := by
    have ht := c.layer_range x
    rw [he] at ht
    exact le_antisymm ((Int.le_ediv_iff_mul_le (by exact_mod_cast c.layers)).mpr ht.1)
      (Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul (by exact_mod_cast c.layers)).mpr ht.2))
  rw [row,row,h]

def first (a d : Marked) := if a.point.position ≤ d.point.position then a else d
def second (a d : Marked) := if a.point.position ≤ d.point.position then d else a

theorem first_point (a d : Marked) : (first a d).point = left a.point d.point := by
  unfold first left
  split <;> rfl

theorem second_point (a d : Marked) : (second a d).point = right a.point d.point := by
  unfold second right
  split <;> rfl

theorem Contact.first (ha : Contact c P ω a) (hd : Contact c P ω d) :
    Contact c P ω (first a d) := by
  unfold Panels.first
  split <;> assumption

theorem Contact.second (ha : Contact c P ω a) (hd : Contact c P ω d) :
    Contact c P ω (second a d) := by
  unfold Panels.second
  split <;> assumption

private theorem cost_split (c : Setup) (a b d e : Marked) {r t x y : ℝ} (hr : r+t = x+y) :
    c.cost (first a d) (first b e) x + c.cost (second a d) (second b e) y =
      c.cost a b r + c.cost d e t := by
  have hy : y = r+t-x := by linarith
  rw [hy]
  unfold first second
  simp only [Setup.cost,Setup.corrected,Penalty.charge,Penalty.duration]
  split <;> split <;> ring

private theorem travel_split (c : Setup) (a b d e : Marked) :
    travel c a b ≤ travel c (first a d) (first b e) +
      travel c (second a d) (second b e) + travel c d e := by
  unfold first second travel
  split <;> split
  · exact le_add_of_nonneg_right (abs_nonneg _) |>.trans (le_add_of_nonneg_right (abs_nonneg _))
  · linarith only [abs_sub_le (c.column b.point:ℝ) (c.column d.point) (c.column a.point),
      abs_sub_le (c.column d.point:ℝ) (c.column e.point) (c.column a.point),
      abs_sub_comm (c.column d.point:ℝ) (c.column e.point)]
  · linarith only [abs_sub_le (c.column b.point:ℝ) (c.column d.point) (c.column a.point),
      abs_sub_le (c.column d.point:ℝ) (c.column e.point) (c.column a.point),
      abs_sub_comm (c.column d.point:ℝ) (c.column e.point)]
  · linarith only [abs_nonneg ((c.column e.point:ℝ)-c.column d.point)]

theorem divider (hs : Spacing J P) (w : Piece c J P s l h ω) (k : ℤ) :
    ∃ d e q p, Contact c P ω d ∧ Contact c P ω e ∧
      c.Follows ω d e q p ∧ before w.a.point = before d.point ∧
      before w.b.point = before e.point ∧ q ≤ bill c P (s,k) ω ∧
      ∀ v ∈ d.point::p, |c.column v-k| ≤ (P:ℤ)+15504 := by
  let z : Point := (s,k)
  let X := (c.track false (c.selected false z P ω)).site ω
  let u := Vertex.site (before w.a.point) (X (before w.a.point))
  let v := Vertex.site (before w.b.point) (X (before w.b.point))
  have hu : c.row u = c.row w.a.point := row_before c rfl
  have hv : c.row v = c.row w.b.point := row_before c rfl
  have ha : |c.row u-z.1| ≤ 4*(J:ℤ) := by rw [hu]; exact w.start
  have hb : |c.row v-z.1| ≤ 4*(J:ℤ) := by rw [hv]; exact w.finish
  have := hs.wide
  have := hs.large
  have hu' : c.Arm P z false ω u := ⟨rfl,by omega⟩
  have hv' : c.Arm P z false ω v := ⟨rfl,by omega⟩
  have ht : u.height ≤ v.height := by
    change 2*before w.a.point ≤ 2*before w.b.point
    have := before_le w.path.time
    omega
  obtain ⟨q,p,hq,hq',hp⟩ := c.along_arm hu' hv' ht
  have h₁ : c.Available P z ω (c.cut P z false u ω) :=
    .inr ⟨false,hu'.1,show 3*|c.row u-z.1| ≤ (P:ℤ) by omega,rfl⟩
  have h₂ : c.Available P z ω (c.cut P z false v ω) :=
    .inr ⟨false,hv'.1,show 3*|c.row v-z.1| ≤ (P:ℤ) by omega,rfl⟩
  refine ⟨_,_,_,_,⟨_,h₁⟩,⟨_,h₂⟩,hq,rfl,rfl,?_,fun x hx => ?_⟩
  · have ht' : (c.row v:ℝ)-c.row u ≤ P := by
      rw [abs_le] at ha hb
      exact_mod_cast (show c.row v-c.row u ≤ (P:ℤ) by omega)
    have he : elapsed c.f u v ≤ (P:ℝ)+1 := (c.elapsed_bound u v).trans (by linarith only [ht'])
    have he' := mul_le_mul_of_nonneg_right he (c.light_nonneg P z ω)
    change q ≤ bill c P z ω
    unfold bill
    linarith only [le_abs_self q,hq',he',c.saving_nonneg P (radius P) z ω,
      c.localBudget_nonneg P (radius P) z ω]
  · have h' := (distance_bounds.mp (c.arm_near (hp x hx))).2
    exact_mod_cast h'

theorem clip (hs : Spacing J P) (w : Piece c J P s l h ω) (hl : l ≤ k) (hh : k < h) :
    ∃ (u : Piece c J P s l k ω) (v : Piece c J P s (k+1) h ω),
      u.q + v.q ≤ w.q + bill c P (s,k) ω ∧
      travel c w.a w.b ≤ travel c u.a u.b + travel c v.a v.b + 2*depth P := by
  obtain ⟨d,e,q,p,hd,he,hq,ha,hb,hq',hp⟩ := divider hs w k
  have ht : travel c d e ≤ 2*depth P := by
    have hu := abs_le.mp (hp _ List.mem_cons_self)
    have hv := abs_le.mp (hp _ hq.last)
    have ht' : |c.column e.point - c.column d.point| ≤ 2*(depth P:ℤ) := by
      rw [abs_le,depth]
      omega
    unfold travel
    exact_mod_cast ht'
  obtain ⟨r,hw,hr⟩ := w.path
  obtain ⟨t,hz,rfl⟩ := hq
  have hL (x y : Vertex) (hx : inside c P l h x) (hy : |c.column y-k| ≤ (P:ℤ)+15504)
      (hu : x.position ≤ y.position+2) : inside c P l k x := by
    have := column_le c hu
    refine ⟨hx.1,?_⟩
    rw [abs_le] at hy
    rw [depth]
    omega
  have hR (x y : Vertex) (hx : inside c P l h x) (hy : |c.column y-k| ≤ (P:ℤ)+15504)
      (hu : y.position ≤ x.position+2) : inside c P (k+1) h x := by
    have := column_le c hu
    refine ⟨?_,hx.2⟩
    rw [abs_le] at hy
    rw [depth]
    omega
  have hp' : ∀ v ∈ d.point::p, inside c P l h v := by
    intro v hv
    have := abs_le.mp (hp v hv)
    unfold inside depth
    omega
  obtain ⟨x,y,m,n,hcost,wx,wy,hx,hy⟩ :=
    sort_walks hL hR hw hz w.columns hp' hp ha hb
  rw [← first_point,← first_point] at wx
  rw [← second_point,← second_point] at wy
  rw [← first_point] at hx
  rw [← second_point] at hy
  let u : Piece c J P s l k ω := ⟨_,_,_,_,w.ha.first hd,w.hb.first he,⟨m,wx,rfl⟩,
    by rw [first_point,row_before c (before_left ha)]; exact w.start,
    by rw [first_point,row_before c (before_left hb)]; exact w.finish,hx⟩
  let v : Piece c J P s (k+1) h ω := ⟨_,_,_,_,w.ha.second hd,w.hb.second he,⟨n,wy,rfl⟩,
    by rw [second_point,row_before c (before_right ha)]; exact w.start,
    by rw [second_point,row_before c (before_right hb)]; exact w.finish,hy⟩
  exact ⟨u,v,(cost_split c w.a w.b d e hcost).trans_le (add_le_add hr.le hq'),
    (travel_split c w.a w.b d e).trans (add_le_add le_rfl ht)⟩

theorem narrow (hs : Spacing J P) (w : Piece c J P s k k ω) :
    -bill c P (s,k) ω ≤ w.q := by
  have hh : ∀ v ∈ w.a.point::w.p, v ∈ c.square (s,k) (depth P+2) := by
    intro v hv
    apply c.around_square
    change Lattice.distance (s,k) (c.tile v) ≤ depth P
    rw [distance_bounds]
    have := hs.wide
    have := abs_le.mp (w.rows v hv)
    have hc := w.columns v hv
    simp only [inside,Setup.tile,abs_le,depth] at hc ⊢
    omega
  obtain ⟨_,ha⟩ := w.ha
  obtain ⟨_,hb⟩ := w.hb
  have ht : margin (depth P+2) P ≤ radius P := le_rfl
  have hx := Setup.local_payment hs ht ha hb w.path hh
  have hy := mul_nonneg (show 0 ≤ (P:ℝ)+1 by positivity) (c.light_nonneg P (s,k) ω)
  unfold bill
  linarith only [hx,hy]

theorem sum_cut (f : ℤ → ℝ) (hl : l ≤ k) (hh : k < h) :
    ∑ i ∈ Finset.Icc l h, f i =
      ∑ i ∈ Finset.Icc l k, f i + ∑ i ∈ Finset.Icc (k+1) h, f i := by
  have he : Finset.Icc l h = Finset.Icc l k ∪ Finset.Icc (k+1) h := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  rw [he,Finset.sum_union]
  refine Finset.disjoint_left.mpr ?_
  simp only [Finset.mem_Icc]
  intros
  omega

theorem sum_start (f : ℤ → ℝ) (hl : l < h) :
    ∑ i ∈ Finset.Icc l h, f i = f l + ∑ i ∈ Finset.Icc (l+1) h, f i := by
  rw [sum_cut f (show l ≤ l from le_rfl) hl]
  simp

theorem fine (hs : Spacing J P) (w : Piece c J P s l h ω) (hl : l ≤ h) :
    -2 * ∑ i ∈ Finset.Icc l h, bill c P (s,i) ω ≤ w.q := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, h = l+n := ⟨(h-l).toNat,by omega⟩
  clear hl
  induction n generalizing l with
  | zero =>
    have he : h = l := by omega
    clear hn
    subst h
    rw [Finset.Icc_self,Finset.sum_singleton]
    linarith only [narrow hs w,bill_nonneg c P (s,l) ω]
  | succ n ih =>
    have ht : l < h := by omega
    obtain ⟨u,v,hq,_⟩ := clip hs w le_rfl ht
    rw [sum_start _ ht]
    linarith only [hq,narrow hs u,ih v (by omega)]

end
end KPZ.Panels
