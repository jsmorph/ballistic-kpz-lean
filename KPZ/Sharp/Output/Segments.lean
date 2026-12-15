module

public import KPZ.Sharp.Output.Optimal

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}
  {t x y : ℤ}

def segment (ω : Inputs) (i : ℤ) :=
  (r.path (later c i ω)).map (fun v => v.shift (slot c i))

def trace (ω : Inputs) (i : ℤ) := (r.mark ω i).point :: r.segment ω i

def Covers (ω : Inputs) (t i : ℤ) := r.groups.active (later c i ω) ∧
  (r.mark ω i).point.height ≤ 2*t ∧ 2*t < (r.mark ω (r.groups.next ω i)).point.height

def Present (ω : Inputs) (t x : ℤ) := ∃ i, r.Covers ω t i ∧ Vertex.site t x ∈ r.trace ω i

theorem trace_eq (ω : Inputs) (i : ℤ) :
    r.trace ω i = ((r.m (later c i ω)).point::r.path (later c i ω)).map
      (fun v => v.shift (slot c i)) := rfl

theorem mark_next (ω : Inputs) (i : ℤ) :
    r.mark ω (r.groups.next ω i) = (r.stop (later c i ω)).shift (slot c i) := by
  rw [Groups.next,add_comm,r.mark_add]; rfl

theorem segment_walk (ω : Inputs) (i : ℤ) :
    Walk c.Λ ω.1 (r.mark ω i).point (r.mark ω (r.groups.next ω i)).point
      (r.reward (later c i ω)) (r.segment ω i) := by
  rw [r.mark_next]
  exact Walk.shift (x := slot c i) (r.path_walk (later c i ω))

theorem trace_mem (h : v ∈ r.trace ω i) : v ∈ corridor g c b := by
  rw [r.trace_eq] at h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  simpa only [corridor,Set.mem_ofPred_eq,slot_across] using
    (r.path_optimal (later c i ω)).1.2 _ hw

theorem trace_add (ω : Inputs) (i j : ℤ) :
    r.trace ω (i+j) = (r.trace (later c j ω) i).map (fun v => v.shift (slot c j)) := by
  simp only [trace_eq,List.map_map,Function.comp_def,Vertex.shift_add,later_add,slot_add]

theorem covers_exists (ω : Inputs) (t : ℤ) : ∃ i, r.Covers ω t i := by
  let P (i : ℤ) := (r.mark ω i).point.height ≤ 2*t
  let T := time c (.site t 0)
  have he (i : ℤ) : P i ↔ time c (r.mark ω i).point ≤ T :=
    (time_le_iff _ (w := .site t 0)).symm
  have hu : ∃ u, ∀ i, P i → i ≤ u := by
    refine ⟨⌊T-b+1⌋,fun i hi => Int.le_floor.mpr ?_⟩
    linarith only [(he i).mp hi,(abs_le.mp (r.mark_time ω i)).1]
  have hl : ∃ i, P i := by
    refine ⟨⌊T-b-1⌋,(he _).mpr ?_⟩
    linarith only [Int.floor_le (T-b-1),(abs_le.mp (r.mark_time ω ⌊T-b-1⌋)).2]
  obtain ⟨k,hk,hk'⟩ := Int.exists_greatest_of_bdd hu hl
  obtain ⟨i,ha,hi,hj⟩ := r.groups.cover ω k
  exact ⟨i,ha,((r.mark_strict ω).monotone hi).trans hk,
    lt_of_not_ge fun h => hj.not_ge (hk' _ h)⟩

theorem covers_unique (h : r.Covers ω t i) (k : r.Covers ω t j) : i = j := by
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim (h.2.2.not_ge (((r.mark_strict ω).monotone
      (r.groups.next_le k.1 he)).trans k.2.1))
  · exact he
  exact False.elim (k.2.2.not_ge (((r.mark_strict ω).monotone
    (r.groups.next_le h.1 he)).trans h.2.1))

theorem present_exists (ω : Inputs) (t : ℤ) : ∃ x, r.Present ω t x := by
  obtain ⟨i,hi⟩ := r.covers_exists ω t
  obtain ⟨x,hx⟩ := site_exists (r.segment_walk ω i) hi.2.1 hi.2.2.le
  exact ⟨x,i,hi,hx⟩

theorem present_unique (h : r.Present ω t x) (k : r.Present ω t y) : x = y := by
  obtain ⟨i,hi,hx⟩ := h
  obtain ⟨j,hj,hy⟩ := k
  obtain rfl := r.covers_unique hi hj
  exact (Vertex.site.inj (height_unique (r.segment_walk ω i) hx hy rfl)).2

def site (ω : Inputs) (t : ℤ) := (r.present_exists ω t).choose

theorem site_present (ω : Inputs) (t : ℤ) : r.Present ω t (r.site ω t) :=
  (r.present_exists ω t).choose_spec

theorem site_eq (h : r.Present ω t x) : r.site ω t = x :=
  r.present_unique (r.site_present ω t) h

theorem site_mem (ω : Inputs) (t : ℤ) : Vertex.site t (r.site ω t) ∈ corridor g c b := by
  obtain ⟨_,_,h⟩ := r.site_present ω t
  exact r.trace_mem h

theorem site_add (ω : Inputs) (t j : ℤ) :
    r.site ω (t+(slot c j).1) = r.site (later c j ω) t + (slot c j).2 := by
  obtain ⟨i,⟨ha,hl,hu⟩,hv⟩ := r.site_present (later c j ω) t
  refine r.site_eq ⟨i+j,⟨by rwa [← later_add],?_,?_⟩,?_⟩
  · rw [r.mark_add,Marked.shift,Vertex.shift_height]; omega
  · rw [r.groups.next_add,r.mark_add,Marked.shift,Vertex.shift_height]; omega
  rw [r.trace_add]
  exact List.mem_map.mpr ⟨_,hv,rfl⟩

end Route

end
end KPZ.Sharp.Output
