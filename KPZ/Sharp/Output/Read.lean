module

public import KPZ.Sharp.Output.Segments

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}
  {t x : ℤ}

def includes (p : Point) (t x : ℤ) (a : Vertex × Vertex × List Vertex) :=
  (a.1.shift p).height ≤ 2*t ∧ 2*t < (a.2.1.shift p).height ∧
  Vertex.site t x ∈ (a.1::a.2.2).map (fun v => v.shift p)

theorem includes_iff (ω : Inputs) (i t x : ℤ) :
    (r.Covers ω t i ∧ Vertex.site t x ∈ r.trace ω i) ↔
    r.groups.active (later c i ω) ∧ includes (slot c i) t x
      ((r.m (later c i ω)).point,(r.stop (later c i ω)).point,r.path (later c i ω)) := by
  rw [Covers,r.mark_next,r.trace_eq,and_assoc,and_assoc]
  rfl

theorem present_measurable (t x : ℤ) : Measurable (fun ω => r.Present ω t x) := by
  simp_rw [Present,r.includes_iff]
  apply Measurable.exists
  intro i
  exact (r.groups.measurable_active.comp (later_law _ _).measurable).and
    ((measurable_of_countable (includes (slot c i) t x)).comp
      ((r.point.prodMk (r.stop_measurable.prodMk r.path_measurable)).comp
        (later_law _ _).measurable))

theorem site_measurable (t : ℤ) : Measurable (fun ω => r.site ω t) := by
  intro S _
  have he : (fun ω => r.site ω t) ⁻¹' S = {ω | ∃ x ∈ S, r.Present ω t x} := by
    ext ω
    exact ⟨fun h => ⟨_,h,r.site_present ω t⟩,fun ⟨x,hx,h⟩ => by
      change r.site ω t ∈ S
      rwa [r.site_eq h]⟩
  rw [he]
  exact measurableSet_setOfPred.mpr (Measurable.exists fun x =>
    measurable_const.and (r.present_measurable t x))

theorem read (h : r.Covers ω t i) (hx : Vertex.site t x ∈ r.trace ω i)
    (he : ∀ p ∈ box c.f (slot c i) 120000, Agree ω η p) : r.site η t = x := by
  have hh := (r.includes_iff _ _ _ _).mp ⟨h,hx⟩
  refine r.site_eq ⟨i,(r.includes_iff _ _ _ _).mpr ?_⟩
  have ha := slot_uses r.groups.active_uses i ω η he
  have hp := slot_uses (r.uses.mono (box_mono c.drift.le (by decide))) i ω η he
  have hd := slot_uses (r.stop_uses.mono (box_mono c.drift.le (by decide))) i ω η he
  have hv := slot_uses (r.path_uses.mono (box_mono c.drift.le (by decide))) i ω η he
  dsimp only at ha hp hd hv
  rwa [← ha,← hp,← hd,← hv]

theorem follows_trace (h : r.groups.active (later c i ω)) (hx : Vertex.site t x ∈ r.trace ω i) :
    r.site ω t = x := by
  have hw := r.segment_walk ω i
  obtain ⟨_,_,_,_,_,_,hl,hu⟩ := hw.split hx
  rcases hu.time.eq_or_lt with he|he
  · have hy := height_unique hw hx hw.last he
    have hh := r.mark_strict ω (r.groups.advance ω (r.groups.next ω i))
    refine r.site_eq ⟨_,⟨r.groups.next_active h,he.ge,he.trans_lt hh⟩,?_⟩
    rw [hy]
    exact List.mem_cons_self
  exact r.site_eq ⟨_,⟨h,hl.time,he⟩,hx⟩

theorem matched (h : r.groups.active (later c i ω)) :
    ∀ v ∈ r.trace ω i, Matches (r.site ω) v := by
  refine matches_all (r.segment_walk ω i) ?_ (fun _ _ => r.follows_trace h)
  exact matches_start (r.segment_walk ω (r.groups.next ω i))
    (r.mark_strict ω (r.groups.advance _ _))
    (fun _ _ => r.follows_trace (r.groups.next_active h))

theorem steps (ω : Inputs) (t : ℤ) : |r.site ω (t+1)-r.site ω t| ≤ 1 := by
  obtain ⟨i,ha,hl,hu⟩ := r.covers_exists ω t
  apply (matched_cost (r.segment_walk ω i) (r.matched ha)).1
  · exact after_mono (b := .site t 0) hl
  have := before_after (r.mark ω (r.groups.next ω i)).point
  omega

theorem matches_path (h : r.groups.active ω) : ∀ v ∈ (r.m ω).point::r.path ω, Matches (r.site ω) v :=
  by simpa only [trace_eq,later_zero,slot_zero,Vertex.shift_zero,show (fun v : Vertex => v) = id by rfl,List.map_id] using
    r.matched (i := 0) (ω := ω) (by simpa using h)

end Route

end
end KPZ.Sharp.Output
