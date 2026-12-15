module

public import KPZ.Recovery.Link

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

open Sharp.Output

namespace Link

variable {c : Setup} (l : Link c) {ω η : Inputs} {i k t x y : ℤ}

def Covers (ω : Inputs) (t i : ℤ) :=
  (l.start ω i).height ≤ 2*t ∧ 2*t < (l.start ω (i+1)).height

def Present (ω : Inputs) (t x : ℤ) :=
  ∃ i, l.Covers ω t i ∧ Vertex.site t x ∈ l.trace ω i

theorem covers_exists (ω : Inputs) (t : ℤ) : ∃ i, l.Covers ω t i := by
  let v := Vertex.site t 0
  let P (i : ℤ) := (l.start ω i).height ≤ v.height
  have hb (i : ℤ) : |c.row (l.start ω i) - i*l.T| ≤ 15503 := c.node_row _ _ _
  have hT : 1 ≤ (l.T:ℤ) := by have := l.large; omega
  have hu : ∃ u, ∀ i, P i → i ≤ u := by
    refine ⟨max 0 (c.row v+15503),fun i hi => ?_⟩
    rcases le_total i 0 with h|h
    · exact h.trans (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left hT h
    have := c.row_mono (show (l.start ω i).height ≤ v.height from hi)
    have := abs_le.mp (hb i)
    omega
  have hl : ∃ i, P i := by
    let i := min 0 (c.row v-15504)
    refine ⟨i,(c.height_lt ?_).le⟩
    have := mul_le_mul_of_nonpos_left hT (show i ≤ 0 from min_le_left _ _)
    have := abs_le.mp (hb i)
    have : i ≤ c.row v-15504 := min_le_right _ _
    omega
  obtain ⟨k,hk,hk'⟩ := Int.exists_greatest_of_bdd hu hl
  exact ⟨k,hk,lt_of_not_ge fun h => (by have := hk' (k+1) h; omega)⟩

theorem covers_unique (h : l.Covers ω t i) (h' : l.Covers ω t k) : i = k := by
  apply le_antisymm
  · exact Int.le_of_lt_add_one ((l.height ω).lt_iff_lt.mp (h.1.trans_lt h'.2))
  exact Int.le_of_lt_add_one ((l.height ω).lt_iff_lt.mp (h'.1.trans_lt h.2))

theorem present_exists (ω : Inputs) (t : ℤ) : ∃ x, l.Present ω t x := by
  obtain ⟨i,hi⟩ := l.covers_exists ω t
  obtain ⟨q,hq⟩ := l.segment_walk ω i
  obtain ⟨x,hx⟩ := site_exists hq hi.1 hi.2.le
  exact ⟨x,i,hi,hx⟩

theorem present_unique (h : l.Present ω t x) (k : l.Present ω t y) : x = y := by
  obtain ⟨i,hi,hx⟩ := h
  obtain ⟨j,hj,hy⟩ := k
  obtain rfl := l.covers_unique hi hj
  obtain ⟨_,hw⟩ := l.segment_walk ω i
  exact (Vertex.site.inj (height_unique hw hx hy rfl)).2

def site (ω : Inputs) (t : ℤ) := (l.present_exists ω t).choose

theorem site_present (ω : Inputs) (t : ℤ) : l.Present ω t (l.site ω t) :=
  (l.present_exists ω t).choose_spec

theorem site_eq (h : l.Present ω t x) : l.site ω t = x :=
  l.present_unique (l.site_present ω t) h

theorem site_add (ω : Inputs) (t i : ℤ) :
    l.site ω (t+(l.origin i).1) = l.site (shift (l.origin i) ω) t+(l.origin i).2 := by
  obtain ⟨k,⟨hl,hu⟩,hv⟩ := l.site_present (shift (l.origin i) ω) t
  refine l.site_eq ⟨k+i,⟨?_,?_⟩,?_⟩
  · rw [start_add,Vertex.shift_height]; omega
  · rw [add_right_comm k i 1,l.start_add ω (k+1),Vertex.shift_height]; omega
  rw [trace_add]
  exact List.mem_map.mpr ⟨_,hv,rfl⟩

end Link

end
end KPZ.Recovery
