module

public import KPZ.Sharp.Transit.Toll

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

structure GatePoint (c : Setup) (u : Fin g.rows) (s : Bool) (i : ℤ)
    (ω : Inputs) (v : Vertex) : Prop where
  road : Through (((auxiliary g c s).route (start c u s)).site ω) v
  wall : OnWall c i ω v
  near : |time c v-(i+height u s)| ≤ g.s/500

theorem gate_exists (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    ∃ v, GatePoint c u s i ω v := by
  let X := (auxiliary g c s).route (start c u s)
  have hx (v : Vertex) (hv : Through (X.site ω) v) : |across c v-height u s| ≤ g.s/1000 :=
    auxiliary_track hg (start_across hg u s) hv
  obtain ⟨v,hv,hw⟩ := meet_at hg ω u s i (X.steps ω) hx
  exact ⟨v,hv,hw,meet_time hg hw (hx v hv)⟩

namespace GatePoint

variable (h : GatePoint c u s i ω v)
include h

theorem at_wall : AtWall c u 12 i ω v := by
  refine ⟨h.wall,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h.near,height_bounds u s,g.s_pos]

theorem in_road (hg : FrameAt g c) (hi : |i| ≤ 100) :
    InWindow c.f (start c u s) 200 v := by
  have he : |(i:ℝ)| ≤ 100 := by exact_mod_cast hi
  apply window_of_time
  rw [start_time hg,abs_le]
  constructor <;> linarith only [abs_le.mp h.near,abs_le.mp he,g.s_le]

theorem compare (hg : FrameAt g c) (hi : |i| ≤ 100) :
    |(stamp c (auxiliary g c s) (start c u s) v ω).value - (labelAt c i v ω).value| ≤
      switch c (auxiliary g c s) (start c u s) (c.label true) (slot c i) ω :=
  stamp_switch h.road (e := c.label true) (d := slot c i) h.wall (h.in_road hg hi)
    (h.at_wall.window (by norm_num))

end GatePoint

theorem enter (hg : FrameAt g c) (h : GatePoint c u s 1 ω v) :
    Spend g c (Choice.center u) ω (issued hg u s ω) (labelAt c 1 v ω) (gate c u s 1 ω) := by
  have ht := abs_le.mp (observed_time hg u s ω 0)
  have hu := abs_le.mp h.near
  rw [slotMark_zero,Int.cast_zero] at ht
  rw [Int.cast_one] at hu
  have hv := observed_through hg u s ω 0
  have hw := observed_window hg u s ω (i := 0) (by decide)
  rw [slotMark_zero] at hv hw
  obtain ⟨q,p,hp,hq,hs⟩ := run hv h.road (by linarith only [ht,hu,g.s_le]) hw
    (h.in_road hg (by decide))
  have hd := (le_abs_self _).trans (h.compare hg (by decide))
  refine ⟨_,_,hp.relabel rfl rfl,fun _ he => road_corridor hg (hs _ he),?_⟩
  have hx := (le_abs_self _).trans (hq.trans
    (mul_le_mul_of_nonneg_right (show time c v-time c (observed hg u s ω).point ≤ 2 by
      linarith only [ht,hu,g.s_le]) (rate_nonneg _ _ _ _)))
  rw [issued,sub_self,add_zero]
  exact add_le_add hx hd

theorem leave (hg : FrameAt g c) (h : GatePoint c u s 63 ω v) :
    Spend g c (Choice.center u) ω (labelAt c 63 v ω) (slotMark c (issued hg u s) 64 ω)
      (gate c u s 63 ω) := by
  have ht := abs_le.mp (observed_time hg u s ω 64)
  have hu := abs_le.mp h.near
  simp only [Int.cast_ofNat] at ht hu
  obtain ⟨q,p,hp,hq,hs⟩ := run h.road (observed_through hg u s ω 64)
    (by linarith only [ht,hu,g.s_le]) (h.in_road hg (by decide))
    (observed_window hg u s ω (i := 64) (by decide))
  have hd := h.compare hg (by decide)
  rw [abs_sub_comm] at hd
  rw [issued_shift]
  refine ⟨_,_,hp.relabel rfl rfl,fun _ he => road_corridor hg (hs _ he),?_⟩
  have hx := (le_abs_self _).trans (hq.trans
    (mul_le_mul_of_nonneg_right (show time c (slotMark c (observed hg u s) 64 ω).point-time c v ≤ 2 by
      linarith only [ht,hu,g.s_le]) (rate_nonneg _ _ _ _)))
  rw [sub_self,add_zero]
  exact add_le_add hx ((le_abs_self _).trans hd)

end
end KPZ.Sharp.Transit
