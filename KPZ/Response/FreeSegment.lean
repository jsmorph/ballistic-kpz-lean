module

public import KPZ.Response.LocalCover
public import KPZ.Response.ColorPaths
public import KPZ.Response.LoopChange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

def gain (B : Box) (M : ℝ) : Set History :=
  Exposure.possible fun x z k => x ∈ B ∧ z ∈ B ∧ M ≤ k

def segments (s t : ℝ) (B : Box) (H : ℝ) : Set Timeline :=
  {ξ | ∃ a b : ℚ, project s t a ≤ project s t b ∧
    ξ (project s t a,project s t b) B ∈ gain B (speed*(project s t b - project s t a) + H)}

def relaxed (s t : ℝ) (B : Box) (H : ℝ) : Set Input :=
  timeline ⁻¹' segments s t B H

def lower (H : ℝ) (n : ℕ) : ℝ := H - 1 / (n + 1 : ℝ)

/-- Free-time gain at a weak threshold, including a cut immediately
before or after a ring. -/
def high (s t : ℝ) (B : Box) (H : ℝ) : Set Input :=
  ⋂ n : ℕ, relaxed s t B (lower H n)

variable {s t H M : ℝ} {B : Box}

theorem gain_closed : Rings.ClosedUnderInsertion (gain B M) :=
  Rings.closed_possible fun _ _ _ _ h he => ⟨he.1,he.2.1,he.2.2.trans (Nat.cast_le.mpr h)⟩

theorem gain_antitone (B : Box) : Antitone (gain B) := by
  rintro _ _ h _ ⟨x,w,hw,hx,he,hs⟩
  exact ⟨x,w,hw,hx,he,h.trans hs⟩

theorem segments_measurable : MeasurableSet (segments s t B H) := by
  simp only [segments,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (MeasurableSet.const _).inter ?_
  exact MeasurableSet.of_discrete.preimage
    ((measurable_pi_apply B).comp (measurable_pi_apply _))

theorem relaxed_measurable : MeasurableSet (relaxed s t B H) :=
  segments_measurable.preimage measurable_timeline

theorem relaxed_antitone (s t : ℝ) (B : Box) : Antitone (relaxed s t B) := by
  rintro _ _ h _ ⟨a,b,he,hg⟩
  exact ⟨a,b,he,gain_antitone B (add_le_add_right h _) hg⟩

theorem relaxed_depends (hst : s ≤ t) :
    Depends (rectangle s t B) (relaxed s t B H) := by
  intro y w he
  simp only [relaxed,Set.mem_preimage,segments,Set.mem_ofPred_eq]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_
  have hs : s ≤ project s t a := le_max_left _ _
  have ht : project s t b ≤ t := max_le hst (min_le_left _ _)
  have hw : timeline y (project s t a,project s t b) B =
      timeline w (project s t a,project s t b) B :=
    local_read (fun m h₁ h₂ i hi => he (show (m,i) ∈ rectangle s t B from
      ⟨(Int.floor_mono hs).trans h₁,h₂.trans_le (Int.ceil_mono ht),hi⟩))
  rw [hw]

theorem relaxed_increasing : Rings.Increasing (relaxed s t B H) := by
  rintro _ _ h₁ h₂ he ⟨a,b,hab,hg⟩
  exact ⟨a,b,hab,gain_closed (h₁.read_sublist h₂ he _ _ _) hg⟩

theorem lower_mono (H : ℝ) : Monotone (lower H) :=
  fun _ _ h => sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) _

theorem lower_lt (H : ℝ) (n : ℕ) : lower H n < H := sub_lt_self _ (by positivity)

theorem high_measurable : MeasurableSet (high s t B H) :=
  MeasurableSet.iInter fun _ => relaxed_measurable

theorem high_tendsto (s t : ℝ) (B : Box) (H : ℝ) :
    Tendsto (fun n => law (relaxed s t B (lower H n))) atTop (𝓝 (law (high s t B H))) :=
  tendsto_measure_iInter_atTop (fun _ => relaxed_measurable.nullMeasurableSet)
    ((relaxed_antitone _ _ _).comp_monotone (lower_mono _)) ⟨0,measure_ne_top _ _⟩

theorem high_antitone (s t : ℝ) (B : Box) : Antitone (high s t B) :=
  fun _ _ h => Set.iInter_mono fun _ =>
    relaxed_antitone s t B (sub_le_sub h le_rfl)

theorem high_depends (hst : s ≤ t) : Depends (rectangle s t B) (high s t B H) :=
  Depends.iInter fun _ => relaxed_depends hst

theorem high_increasing : Rings.Increasing (high s t B H) := by
  intro y w hy hw he h
  exact Set.mem_iInter.mpr fun n => relaxed_increasing hy hw he (Set.mem_iInter.mp h n)

theorem high_change (hst : s ≤ t) (hp : law (high s t B H) ≠ 0) :
    Nonempty (Addition (rectangle s t B) (high s t B H)) :=
  Addition.exists_of_increasing high_measurable (high_depends hst)
    (increasing (G := {y | Regular y}) regular fun _ hy _ hw => high_increasing hy hw) hp

theorem crossing_subset (hst : s ≤ t) {z : ℤ} (hz : z ∈ B) :
    crossing s t B z 0 (speed*(t-s) + H) ⊆ high s t B H := by
  obtain ⟨a,ha⟩ := exists_rat_lt s
  obtain ⟨b,hb⟩ := exists_rat_gt t
  intro y hy
  have hz' : z ∈ window z 0 := by simp
  obtain ⟨w,hw,he,hs⟩ := hy z hz' z hz'
  refine Set.mem_iInter.mpr fun n => ⟨a,b,?_,?_⟩ <;>
    rw [project_left ha.le,project_right hst hb.le]
  · exact hst
  · exact ⟨z,w,hw,hz,he.symm ▸ hz,(add_le_add_right (lower_lt H n).le _).trans hs⟩

theorem high_iff {y : Input} :
    y ∈ high s t B H ↔ ∀ M < H, y ∈ relaxed s t B M := by
  constructor
  · intro hy M hm
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hm)
    have he : M ≤ lower H n := by unfold lower; linarith
    exact relaxed_antitone s t B he (Set.mem_iInter.mp hy n)
  exact fun h => Set.mem_iInter.mpr fun n => h _ (lower_lt _ n)

theorem high_repeated {u : ℝ≥0} {z : ℤ} {p : ℝ} (hz : z ∈ B) (hp : 0 ≤ p)
    (h : p ≤ (historyLaw B u).real (Ramp.forcing z 0 (speed*u + H))) (s : ℝ) (k : ℕ) :
    p^k ≤ law.real (high s (s+k*(u:ℝ)) B (k*H)) := by
  refine le_trans ?_ (measureReal_mono (crossing_subset (le_add_of_nonneg_right
    (by positivity : 0 ≤ k*(u:ℝ))) hz))
  rw [crossing_mass,add_sub_cancel_left,
    show duration s (s+k*(u:ℝ)) = k*u by simp [duration,Real.toNNReal_mul],
    show speed*(k*(u:ℝ)) + k*H = k*(speed*u + H) by ring]
  exact Force.forcing_repeat hp h k

end Band

end Coordinates

end Response

end
end KPZ
