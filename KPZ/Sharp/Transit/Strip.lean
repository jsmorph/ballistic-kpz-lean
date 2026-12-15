module

public import KPZ.Sharp.Transit.Observed

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
  {d e f : Marked} {r q x y A B : ℝ}

def Strip (g : Grid) (c : Setup) (u : Fin g.rows) (r : ℝ) (ω : Inputs)
    (d e : Marked) (q : ℝ) :=
  ∃ x p, c.Follows ω d e x p ∧ x ≤ q ∧
    ∀ v ∈ d.point::p, |across c v-Choice.center u| ≤ r*g.s

theorem Strip.append (h : Strip g c u r ω d e x) (k : Strip g c u r ω e f y) :
    Strip g c u r ω d f (x+y) := by
  obtain ⟨_,_,hx,hx',hv⟩ := h
  obtain ⟨_,_,hy,hy',hw⟩ := k
  refine ⟨_,_,hx.append hy,add_le_add hx' hy',?_⟩
  intro v he
  rw [← List.cons_append,List.mem_append] at he
  exact he.elim (hv v) (fun ht => hw _ (List.mem_cons_of_mem _ ht))

theorem Strip.spend (h : Strip g c u r (viewAt c u false ω) d e q) (hr : r ≤ 3) :
    Spend g c (Choice.center u) ω d e q := by
  obtain ⟨x,p,hp,hx,hv⟩ := h
  refine ⟨x,p,follows_sample (b := height u false) (s := false) hp ?_,?_,hx⟩
  · rw [height_false]
    exact fun _ he => (hv _ he).trans (mul_le_mul_of_nonneg_right hr g.s_pos.le)
  exact fun _ he => (hv _ he).trans (mul_le_mul_of_nonneg_right (by linarith) g.s_pos.le)

theorem Strip.direct (h : Strip g c u r ω d e q) (hr : r ≤ 20) :
    Spend g c (Choice.center u) ω d e q := by
  obtain ⟨x,p,hp,hx,hv⟩ := h
  exact ⟨x,p,hp,fun _ he => (hv _ he).trans
    (mul_le_mul_of_nonneg_right hr g.s_pos.le),hx⟩

def wallRate (c : Setup) (i : ℤ) := rate c (c.label true) (slot c i)

theorem wallRate_nonneg (c : Setup) (i : ℤ) (ω : Inputs) : 0 ≤ wallRate c i ω :=
  rate_nonneg _ _ _ _

theorem wallRate_small (c : Setup) (i : ℤ) : Small c.Λ (wallRate c i) 50000000 :=
  rate_small (l := c.label true) c.mean _

theorem wallRate_uses (c : Setup) (hi : |i| ≤ 100) :
    Uses (box c.f 0 407) (wallRate c i) :=
  rate_uses (slot_mem c (R := 100) hi) _

def AtWall (c : Setup) (u : Fin g.rows) (r : ℝ) (i : ℤ) (ω : Inputs) (v : Vertex) :=
  OnWall c i ω v ∧ |time c v-(i+Choice.center u)| ≤ r*g.s

theorem AtWall.window (h : AtWall c u r i ω v) (hr : r ≤ 15) :
    InWindow c.f (slot c i) 200 v := by
  apply window_of_time
  rw [slot_origin,abs_le]
  constructor <;> linarith only [abs_le.mp h.2,abs_le.mp (center_bounds u),
    mul_le_mul_of_nonneg_right hr g.s_pos.le,g.s_le]

theorem AtWall.near (h : AtWall c u r i ω v) (hg : FrameAt g c) :
    |across c v-Choice.center u| ≤ (r+1)*g.s := by
  have ht := h.2
  rw [time_eq,abs_le] at ht
  rw [abs_le]
  constructor <;> linarith only [ht,abs_le.mp (h.1.along_bound hg),g.s_pos]

theorem arm (hg : FrameAt g c) (hr : r ≤ 15)
    (hv : AtWall c u r i ω v) (hw : AtWall c u r i ω w) (ht : time c v ≤ time c w) :
    Strip g c u (r+1) ω (labelAt c i v ω) (labelAt c i w ω)
      (2*r*g.s*wallRate c i ω) := by
  obtain ⟨x,p,hp,hx,hs⟩ := run (l := c.label true) (a := slot c i)
    hv.1 hw.1 ht (hv.window hr) (hw.window hr)
  refine ⟨x,p,hp,(le_abs_self _).trans (hx.trans (mul_le_mul_of_nonneg_right
    (by linarith only [abs_le.mp hv.2,abs_le.mp hw.2]) (wallRate_nonneg c _ _))),?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := hp.between hz
  have he : AtWall c u r i ω z := by
    refine ⟨hs z hz,?_⟩
    rw [abs_le]
    have hl : time c v ≤ time c z := time_mono c h₁
    have hu : time c z ≤ time c w := time_mono c h₂
    constructor <;> linarith only [hl,hu,abs_le.mp hv.2,abs_le.mp hw.2]
  exact he.near hg

end
end KPZ.Sharp.Transit
