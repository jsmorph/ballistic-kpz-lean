module

public import KPZ.Sharp.Transit.Contact

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

theorem plus_anchor (hl : l.negative = false) (a : Point) (i : ℤ) :
    l.anchor a i = a+slot c i := by
  simp only [Label.anchor,Label.frame,hl,Bool.false_eq_true,ite_false,slot_eq,Frame.period,
    add_comm _ a]
  ext <;> simp

theorem through_slot (hl : l.negative = false) (i : ℤ)
    (h : Through ((l.route a).site (later c i ω)) v) :
    Through ((l.route a).site ω) (v.shift (slot c i)) := by
  rw [← l.route_anchor a i,plus_anchor hl,Label.through_translate]
  exact h

theorem stamp_slot (hl : l.negative = false) (a : Point) (i : ℤ) (v : Vertex) (ω : Inputs) :
    (stamp c l a v (later c i ω)).shift (slot c i) = stamp c l a (v.shift (slot c i)) ω := by
  rw [Marked.shift,stamp,stamp,later,← localValue_translate,← plus_anchor hl,
    localValue_anchor c.layers]

def station (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  if s then (c.label false).vertex (start c u s) ω else contact hg u ω

theorem station_through (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    Through ((road c u s).site ω) (station hg u s ω) := by
  cases s
  · exact (contact_joint hg u ω).1
  rfl

theorem station_wall (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    OnWall c 0 ω (station hg u false ω) := (contact_joint hg u ω).2

theorem station_time (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    |time c (station hg u s ω)-height u s| ≤ g.s/500 := by
  cases s
  · exact joint_time hg (contact_joint hg u ω)
  change |time c (.site (start c u true).1 _)-_| ≤ _
  rw [time_site,(start_coords hg u true).1,mul_div_cancel_right₀ _
    (Nat.cast_pos.mpr c.layers).ne',sub_self,abs_zero]
  exact div_nonneg g.s_pos.le (by norm_num)

theorem station_window (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    InWindow c.f (start c u s) 200 (station hg u s ω) :=
  window_of_time (by
    rw [start_time hg]
    exact (station_time hg u s ω).trans (by linarith [g.s_le]))

theorem station_finite (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    (Set.range (station hg u s)).Finite := by
  apply (finite_cells (box_finite c.f (start c u s) (200+3))).subset
  rintro _ ⟨ω,rfl⟩
  exact box_add ((c.label false).anchor_near c.drift.le _
    (index_bound c.layers (station_window hg u s ω)))
    ((Label.visit_index c.layers (l := c.label false) (a := start c u s)
      (station_through hg u s ω)).cell_mem c.scale)

theorem station_measurable (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Measurable (station hg u s) := by
  cases s
  · exact contact_measurable hg u
  exact (measurable_of_countable (Vertex.site (start c u true).1)).comp
    ((road c u true).measurable (start c u true).1)

theorem station_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Uses (box c.f 0 407) (station hg u s) := by
  cases s
  · exact contact_uses hg u
  have hu := ((c.label false).mark_site c.scale (start c u true)).1
  exact (hu.comp (Vertex.site (start c u true).1)).mono fun _ hp =>
    box_mono c.drift.le (by decide) (box_add (start_near hg u true) hp)

theorem shifted_time (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    |time c ((station hg u s (later c i ω)).shift (slot c i))-(i+height u s)| ≤ g.s/500 := by
  rw [slot_time,add_comm (i:ℝ),add_sub_add_right_eq_sub]
  exact station_time hg u s _

theorem shifted_through (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    Through ((road c u s).site ω) ((station hg u s (later c i ω)).shift (slot c i)) :=
  through_slot (l := c.label false) (a := start c u s) rfl _ (station_through _ _ _ _)

theorem shifted_wall (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) (i : ℤ) :
    OnWall c i ω ((station hg u false (later c i ω)).shift (slot c i)) := by
  simpa only [zero_add] using!
    (on_shift c 0 i 0 ω (station hg u false (later c i ω))).mpr (station_wall _ _ _)

theorem shifted_label (c : Setup) (ω : Inputs) (v : Vertex) (i : ℤ) :
    (labelAt c 0 v (later c i ω)).shift (slot c i) = labelAt c i (v.shift (slot c i)) ω := by
  simpa only [zero_add] using! (label_shift c 0 i 0 ω v).symm

end
end KPZ.Sharp.Transit
