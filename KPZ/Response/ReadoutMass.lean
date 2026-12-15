module

public import KPZ.Response.EncounterMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Marks Experiment
open scoped ENNReal

def density (e : Experiment) (N : ℝ≥0) : Sample → ℝ≥0∞ :=
  (fun q : Site => ENNReal.ofReal (Function.uncurry e.combined q)) ∘ site N

@[fun_prop] theorem density_measurable (e : Experiment) (N : ℝ≥0) : Measurable (density e N) :=
  (show Measurable (Function.uncurry e.combined) from
    measurable_from_prod_countable_right e.combined_measurable).ennreal_ofReal.comp
      (site_measurable N)

theorem mass_eq (e : Experiment) (N : ℝ≥0) {E : Set Sample} (hE : MeasurableSet E) :
    mass e N E = ∫⁻ a in Set.Ioc (0:ℝ) N, ∑' z : ℤ,
      ∫⁻ y, E.indicator (density e N) ((z,a),y) ∂law := by
  have hm := (density_measurable e N).indicator hE
  have hu : Measurable (Function.uncurry fun c y => E.indicator (density e N) (c,y)) := hm
  rw [mass,Trials.weighted,withDensity_apply _ hE,← lintegral_indicator hE]
  change (∫⁻ p, E.indicator (density e N) p ∂markedLaw N) = _
  rw [markedLaw,centers,lintegral_prod _ hm.aemeasurable,
    lintegral_prod_symm _ hu.lintegral_prod_right.aemeasurable]
  simp_rw [lintegral_count]

theorem mass_time (e : Experiment) (N : ℝ≥0) {I : Set ℝ} (hI : MeasurableSet I) :
    mass e N {p | p.1.2 ∈ I} = timeMass N (I ∩ Set.Ioc (0:ℝ) N) e.combined := by
  have hm : MeasurableSet {p : Sample | p.1.2 ∈ I} := hI.preimage measurable_fst.snd
  rw [mass_eq _ _ hm,timeMass,
    ← Measure.restrict_restrict hI,← lintegral_indicator hI]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  by_cases h : a ∈ I
  · rw [Set.indicator_of_mem h,cutMass,lintegral_tsum
      (fun i => (e.combined_measurable i).ennreal_ofReal.aemeasurable)]
    apply tsum_congr
    intro z
    have hh (y : Input) : ((z,a),y) ∈ {p : Sample | p.1.2 ∈ I} := h
    simp_rw [Set.indicator_of_mem (hh _)]
    exact (cuts_law N (c := (z,a)) ha).lintegral_comp (e.combined_measurable z).ennreal_ofReal
  · have hh (z : ℤ) (y : Input) : ((z,a),y) ∉ {p : Sample | p.1.2 ∈ I} := h
    simp [Set.indicator_of_notMem (hh _ _),Set.indicator_of_notMem h]

end Coordinates

end Response

end
end KPZ
