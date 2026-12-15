module

public import KPZ.Response.Matching
public import KPZ.Response.TimedMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

/-- The one-system weighted measure of §29, with the times and the
intermediate clocks retained. -/
def mass (e : Experiment) (N : ℝ≥0) : Measure Sample :=
  weighted (markedLaw N) (fun p => e.combined p.1.1 (cuts N p))

def truncated (e : Experiment) (N n : ℝ≥0) (L : ℝ) (p : Sample) :=
  e.clipped n L p.1.1 (cuts N p)

def productWeight (e f : Experiment) (N n : ℝ≥0) (L : ℝ) (p : Points) :=
  truncated e N n L p.1 * truncated f N n L p.2

def pairMass (e f : Experiment) (N n : ℝ≥0) (L : ℝ) :=
  weighted (pairLaw N) (productWeight e f N n L)

variable {e f : Experiment} {N n : ℝ≥0} {L : ℝ}

theorem mass_finite (he : e.Separated) (N : ℝ≥0) : IsFiniteMeasure (mass e N) :=
  weighted_finite (((site_law N).integrable_comp_of_integrable
    (Experiment.site_X he N).1).add
    ((site_law N).integrable_comp_of_integrable (Experiment.site_Y he N).1))
    (ae_of_all _ (fun _ => e.combined_nonneg _ _))

theorem mass_total (he : e.Separated) (N : ℝ≥0) :
    (mass e N).real Set.univ = e.response N + e.merger N := by
  have h₁ := (site_law N).integrable_comp_of_integrable (Experiment.site_X he N).1
  have h₂ := (site_law N).integrable_comp_of_integrable (Experiment.site_Y he N).1
  have h₀ : 0 ≤ᵐ[markedLaw N] fun p => e.combined p.1.1 (cuts N p) :=
    ae_of_all _ (fun _ => e.combined_nonneg _ _)
  have h : Integrable (fun p => e.combined p.1.1 (cuts N p)) (markedLaw N) := h₁.add h₂
  rw [mass,weighted_real h h₀ MeasurableSet.univ,setIntegral_univ]
  refine (integral_preserving (site_law N) (show Measurable (Function.uncurry e.combined)
    from measurable_from_prod_countable_right e.combined_measurable)).trans ?_
  exact (integral_add (Experiment.site_X he N).1 (Experiment.site_Y he N).1).trans
    (congrArg₂ (· + ·) (Experiment.site_X he N).2 (Experiment.site_Y he N).2)

theorem truncated_measurable (e : Experiment) (N n : ℝ≥0) (L : ℝ) :
    Measurable (truncated e N n L) :=
  (show Measurable (Function.uncurry (e.clipped n L)) from
    measurable_from_prod_countable_right (e.clipped_measurable n L)).comp (site_measurable N)

theorem truncated_nonneg (e : Experiment) (N n : ℝ≥0) (hL : 0 ≤ L) (p : Sample) :
    0 ≤ truncated e N n L p := e.clipped_nonneg n hL _ _

theorem pairMass_le (e f : Experiment) (N n : ℝ≥0) (hL : 0 ≤ L) :
    pairMass e f N n L ≤ (mass e N).prod (mass f N) := by
  have h (a : Experiment) :
      weighted (markedLaw N) (truncated a N n L) ≤ mass a N := by
    apply withDensity_mono
    filter_upwards [Experiment.site_marked (site_law N)] with p hp
    exact ENNReal.ofReal_le_ofReal (a.clipped_le n hL hp _)
  have : SFinite (mass f N) := by unfold mass weighted; infer_instance
  refine le_trans (le_of_eq ?_) (Measure.prod_mono (h e) (h f))
  rw [weighted,weighted,prod_withDensity (truncated_measurable e N n L).ennreal_ofReal
    (truncated_measurable f N n L).ennreal_ofReal]
  exact congrArg (pairLaw N).withDensity (funext fun p =>
    ENNReal.ofReal_mul (truncated_nonneg e N n hL p.1))

theorem pairMass_finite (he : e.Separated) (hf : f.Separated) (N n : ℝ≥0) (hL : 0 ≤ L) :
    IsFiniteMeasure (pairMass e f N n L) := by
  have := mass_finite he N
  have := mass_finite hf N
  exact ⟨((pairMass_le e f N n hL) Set.univ).trans_lt (measure_lt_top _ _)⟩

theorem pairMass_outside (he : e.Separated) (hf : f.Separated) (N n : ℝ≥0) (hL : 0 ≤ L)
    (s t : Set Sample) :
    (pairMass e f N n L).real (s ×ˢ t)ᶜ ≤
      (mass e N).real sᶜ * (mass f N).real Set.univ +
      (mass e N).real Set.univ * (mass f N).real tᶜ := by
  have := mass_finite he N
  have := mass_finite hf N
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (pairMass_le e f N n hL _)).trans ?_
  rw [Set.compl_prod_eq_union]
  refine (measureReal_union_le _ _).trans_eq ?_
  simp only [Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]

end Coordinates

end Response

end
end KPZ
