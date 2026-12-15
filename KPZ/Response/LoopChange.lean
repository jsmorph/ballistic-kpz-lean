module

public import KPZ.Response.LoopGain
public import KPZ.Response.Addition

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Ramp

def rectangle (s t : ℝ) (B : Box) : Set Tile :=
  {i | ⌊s⌋ ≤ i.1 ∧ i.1 < ⌈t⌉ ∧ i.2 ∈ B}

def crossing (s t : ℝ) (B : Box) (z : ℤ) (r : ℕ) (U : ℝ) : Set Input :=
  {y | read y s t B ∈ forcing z r U}

variable {s t U : ℝ} {B : Box} {z : ℤ} {r : ℕ}

theorem crossing_measurable : MeasurableSet (crossing s t B z r U) :=
  MeasurableSet.of_discrete.preimage
    (show Measurable (fun y => read y s t B) from (measurable_pi_apply B).comp
      (show Measurable (fun y => read y s t) by fun_prop))

theorem crossing_depends : Depends (rectangle s t B) (crossing s t B z r U) := by
  intro y w h
  exact iff_of_eq (congrArg (· ∈ forcing z r U) (local_read (fun m hm hm' x hx =>
    h (show (m,x) ∈ rectangle s t B from ⟨hm,hm',hx⟩))))

theorem crossing_increasing : Increasing (crossing s t B z r U) :=
  increasing (G := {y | Regular y}) regular fun _ hy _ hw h he =>
    Force.forcing_sublist he (Regular.read_sublist hy hw h s t B) le_rfl

theorem crossing_mass (s t : ℝ) (B : Box) (z : ℤ) (r : ℕ) (U : ℝ) :
    law.real (crossing s t B z r U) =
      (historyLaw B (duration s t)).real (forcing z r U) :=
  ((clocks_in _ B).comp (read_law s t)).measureReal_preimage
    MeasurableSet.of_discrete.nullMeasurableSet

theorem crossing_change {L : ℝ} (h : exp (-L) ≤ law.real (crossing s t B z r U)) :
    ∃ a : Addition (rectangle s t B) (crossing s t B z r U),
      (law.prod noiseLaw).map a.act ≤ ENNReal.ofReal (exp L) • law := by
  have hp : law (crossing s t B z r U) ≠ 0 := by
    intro he
    rw [Measure.real,he,ENNReal.toReal_zero] at h
    exact (exp_pos _).not_ge h
  obtain ⟨a⟩ := Addition.exists_of_increasing crossing_measurable crossing_depends
    crossing_increasing hp
  have hl : (law.real (crossing s t B z r U))⁻¹ ≤ exp L := by
    rw [exp_neg] at h
    exact inv_le_of_inv_le₀ (exp_pos _) h
  exact ⟨a,(a.density hp).trans (Measure.le_iff'.mpr fun _ =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _)⟩

/-- The change on one candidate box in §30. -/
theorem loop_change {q : ℝ} (h : Force.LoopProbability q) :
    ∃ D L : ℝ, 0 < D ∧ 0 < L ∧ ∀ H : ℝ, 1 ≤ H →
      ∀ᶠ t : ℝ≥0 in atTop, ∀ R : ℕ, D*spatialWidth t ≤ R → ∀ (z : ℤ) (s : ℝ),
        ∃ a : Addition (rectangle s (s+t) (window z R))
          (crossing s (s+t) (window z R) z 0 (speed*t + H*beta (4*t))),
          (law.prod noiseLaw).map a.act ≤ ENNReal.ofReal (exp (L*H^q)) • law := by
  obtain ⟨D,L,hD,hL,h⟩ := h
  refine ⟨D,L,hD,hL,fun H hH => ?_⟩
  filter_upwards [h H hH] with t ht R hR z s
  apply crossing_change
  rw [crossing_mass,show duration s (s+t) = t by simp [duration]]
  exact ht R hR z

end Coordinates

end Response

end
end KPZ
