module

public import KPZ.Sharp.Transit.Stations

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}

def raw (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  stamp c (c.label (!s)) (if s then start c u s else slot c 0) (station hg u s ω) ω

def observed (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  raw hg u s (viewAt c u s ω)

def issued (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  stamp c (auxiliary g c s) (start c u s) (observed hg u s ω).point ω

def gap (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :=
  (observed hg u s ω).value - (issued hg u s ω).value

theorem raw_left (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    raw hg u false ω = labelAt c 0 (station hg u false ω) ω := rfl

theorem raw_right (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    raw hg u true ω = stamp c (c.label false) (start c u true) (station hg u true ω) ω := rfl

theorem observed_point (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    (observed hg u s ω).point = station hg u s (viewAt c u s ω) := rfl

theorem issued_point (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) :
    (issued hg u s ω).point = (observed hg u s ω).point := rfl

theorem observed_shift (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) (ω : Inputs) (i : ℤ) :
    slotMark c (observed hg u s) i ω = slotMark c (raw hg u s) i (viewAt c u s ω) := by
  rw [slotMark,observed,viewAt_later]; rfl

theorem observed_measurable (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Measurable (fun ω => (observed hg u s ω).point) :=
  (station_measurable hg u s).comp (viewAt_law _ _ _).measurable

theorem observed_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Uses (box c.f 0 407) (fun ω => (observed hg u s ω).point) :=
  sample_uses (station_uses hg u s) _ _ _ _

theorem tagged_uses {V : Inputs → Vertex} (ha : a ∈ box c.f 0 100) (l : Label c.f)
    (hv : Uses (box c.f 0 407) V) (hw : ∀ ω, InWindow c.f a 200 (V ω)) :
    Uses (box c.f 0 407) (fun ω => (stamp c l a (V ω) ω).value) := by
  intro ω η he
  dsimp only
  rw [hv ω η he]
  exact stamp_uses ha l (hw η) ω η he

theorem tagged_regular {V : Inputs → Vertex} (a : Point) (l : Label c.f)
    (hv : Measurable V) (hf : (Set.range V).Finite) :
    Regular c.Λ (fun ω => (stamp c l a (V ω) ω).value) := by
  have h := finite_choice (μ := inputs c.Λ) hv hf (g := fun v ω => (stamp c l a v ω).value)
    (fun v => (stamp_regular _ _ _ v).meas) (fun v => (stamp_regular _ _ _ v).int)
  exact ⟨h.1,h.2⟩

theorem raw_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Uses (box c.f 0 407) (fun ω => (raw hg u s ω).value) := by
  apply tagged_uses _ _ (station_uses hg u s)
  · intro ω
    cases s
    · apply window_of_time
      rw [ite_eq_right (by decide),slot_origin,Int.cast_zero,abs_le]
      constructor <;> linarith only [abs_le.mp (station_time hg u false ω),
        abs_le.mp (height_le u false),g.s_le]
    exact station_window hg u true ω
  cases s
  · exact slot_mem c (by decide)
  exact box_mono c.drift.le (by decide) (start_near hg _ _)

theorem observed_regular (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Regular c.Λ (fun ω => (observed hg u s ω).value) := by
  have h : Regular c.Λ (fun ω => (raw hg u s ω).value) :=
    tagged_regular _ _ (station_measurable _ _ _) (station_finite hg u s)
  have hs := viewAt_law c u s
  exact ⟨h.meas.comp hs.measurable,hs.integrable_comp_of_integrable h.int⟩

theorem issued_regular (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Regular c.Λ (fun ω => (issued hg u s ω).value) :=
  tagged_regular _ _ (observed_measurable hg u s) ((station_finite hg u s).subset
    (Set.range_subset_iff.mpr (fun ω => Set.mem_range_self (viewAt c u s ω))))

theorem gap_regular (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Regular c.Λ (gap hg u s) := (observed_regular hg u s).sub (issued_regular hg u s)

theorem gap_uses (hg : FrameAt g c) (u : Fin g.rows) (s : Bool) :
    Uses (box c.f 0 407) (gap hg u s) := by
  have ho : Uses (box c.f 0 407) (fun ω => (observed hg u s ω).value) :=
    sample_uses (raw_uses hg u s) _ _ _ _
  have hi : Uses (box c.f 0 407) (fun ω => (issued hg u s ω).value) :=
    tagged_uses (box_mono c.drift.le (by decide) (start_near hg u s)) _
      (observed_uses hg u s) (fun ω => station_window hg u s _)
  exact (ho.pair hi).comp (fun x => x.1-x.2)

end
end KPZ.Sharp.Transit
