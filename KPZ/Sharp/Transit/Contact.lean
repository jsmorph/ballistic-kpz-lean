module

public import KPZ.Sharp.Transit.Charges

@[expose] public section

namespace KPZ.Sharp.Transit

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Packing Output

variable {g : Grid} {c : Setup} {s : Bool} {u : Fin g.rows} {i j k : ℤ}
  {v w : Vertex} {ω η : Inputs} {a : Point} {l : Label c.f}
open scoped Classical

theorem slot_origin (c : Setup) (i : ℤ) : time c (origin (slot c i)) = i := by
  rw [slot,(origin_coords c i 0).1,Int.cast_zero,add_zero]

theorem meet_at (hg : FrameAt g c) (ω : Inputs) (u : Fin g.rows) (s : Bool) (i : ℤ)
    {X : ℤ → ℤ} (hx : steps X)
    (ht : ∀ v, Through X v → |across c v-height u s| ≤ g.s/1000) :
    ∃ v, Through X v ∧ OnWall c i ω v := by
  let j (k : ℤ) := k*c.f.layers
  have h (k : ℤ) : |(k:ℝ)-along c (pointAt X (j k))-height u s| ≤ g.s/1000 := by
    have he : time c (pointAt X (j k)) = k := by
      dsimp only [j]
      rw [pointAt,time_site,Int.cast_mul,Int.cast_natCast,
        mul_div_cancel_right₀ _ (Nat.cast_pos.mpr c.layers).ne']
    rw [← he,time_eq,add_sub_cancel_left]
    exact ht _ rfl
  have hh : j (i-4) ≤ j (i+4) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h₁ := abs_le.mp (h (i-4))
  have h₂ := abs_le.mp (h (i+4))
  simp only [Int.cast_sub,Int.cast_add,Int.cast_ofNat] at h₁ h₂
  obtain ⟨v,hv,hw,_⟩ := meet_wall (i := i) hg ω hx hh
    (by linarith only [h₁,abs_le.mp (height_le u s),g.s_le])
    (by linarith only [h₂,abs_le.mp (height_le u s),g.s_le])
  exact ⟨v,hv,hw⟩

theorem meet_time (hg : FrameAt g c) (hw : OnWall c i ω v)
    (ht : |across c v-height u s| ≤ g.s/1000) :
    |time c v-(i+height u s)| ≤ g.s/500 := by
  rw [time_eq,abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp (hw.along_bound hg)]

def Joint (c : Setup) (u : Fin g.rows) (ω : Inputs) (v : Vertex) :=
  Through ((road c u false).site ω) v ∧ OnWall c 0 ω v

theorem joint_time (hg : FrameAt g c) (h : Joint c u ω v) :
    |time c v-height u false| ≤ g.s/500 := by
  simpa only [Int.cast_zero,zero_add] using meet_time hg h.2 (road_track hg h.1)

theorem joint_uses (hg : FrameAt g c) (u : Fin g.rows) (v : Vertex) :
    Uses (box c.f 0 407) (fun ω => Joint c u ω v) := by
  by_cases h : |time c v-height u false| ≤ g.s/500
  · have hm := through_uses (box_mono c.drift.le (by decide : 2 ≤ 100) (start_near hg u false))
      (c.label false) (window_of_time (v := v) (by rw [start_time hg]; linarith [g.s_le]))
    have hn := through_uses (slot_mem c (i := 0) (R := 100) (by decide)) (c.label true)
      (window_of_time (v := v) (by
        rw [slot_origin,Int.cast_zero,abs_le]
        constructor <;> linarith only [abs_le.mp h,abs_le.mp (height_le u false),g.s_le]))
    exact (hm.pair hn).comp (fun p => p.1 ∧ p.2)
  intro ω η _
  exact propext ⟨fun he => False.elim (h (joint_time hg he)),
    fun he => False.elim (h (joint_time hg he))⟩

local instance : Nonempty Vertex := ⟨.site 0 0⟩

def vertices : ℕ → Vertex := (exists_surjective_nat Vertex).choose

theorem joint_exists (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    ∃ i, Joint c u ω (vertices i) := by
  obtain ⟨v,hv,hw⟩ := meet_at hg ω u false 0 ((road c u false).steps ω)
    (fun _ hv => road_track hg hv)
  obtain ⟨i,hi⟩ := (exists_surjective_nat Vertex).choose_spec v
  exact ⟨i,by rw [vertices,hi]; exact ⟨hv,hw⟩⟩

def contact (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :=
  vertices (Nat.find (joint_exists hg u ω))

theorem contact_joint (hg : FrameAt g c) (u : Fin g.rows) (ω : Inputs) :
    Joint c u ω (contact hg u ω) := Nat.find_spec (joint_exists hg u ω)

theorem contact_measurable (hg : FrameAt g c) (u : Fin g.rows) : Measurable (contact hg u) :=
  (measurable_of_countable vertices).comp (measurable_find (joint_exists hg u) (fun _ =>
    (through_measurable _ _).inter
      (measurableSet_setOfPred.mpr (c.on_measurable true (tile 0 0) _))))

theorem contact_uses (hg : FrameAt g c) (u : Fin g.rows) :
    Uses (box c.f 0 407) (contact hg u) := by
  intro ω η h
  apply congrArg vertices
  apply le_antisymm
  · apply Nat.find_min'
    exact (Iff.of_eq (joint_uses hg u _ ω η h)).mpr (contact_joint hg _ _)
  apply Nat.find_min'
  exact (Iff.of_eq (joint_uses hg u _ ω η h)).mp (contact_joint hg _ _)

end
end KPZ.Sharp.Transit
