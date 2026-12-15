module

public import KPZ.Response.AnnulusIntegral
public import KPZ.Response.EncounterMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal

def weight (e : Experiment) (N : ℝ≥0) (x : ℤ) (y : Input) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (e.combined x (split N a y))

def accumulated (N : ℝ≥0) (f : ℤ → Input → ℝ → ℝ≥0∞) (y : Input) :=
  ∫⁻ a in Set.Ioc (0:ℝ) N, ∑' x, f x y a

def totalWeight (e : Experiment) (N : ℝ≥0) := accumulated N (weight e N)

variable {e : Experiment} {N : ℝ≥0} {f : ℤ → Input → ℝ → ℝ≥0∞}

theorem weight_measurable (e : Experiment) (N : ℝ≥0) (x : ℤ) :
    Measurable (Function.uncurry (weight e N x)) :=
  (e.combined_measurable x).ennreal_ofReal.comp
    (show Measurable (fun p : Input × ℝ => split N p.2 p.1) by unfold split; fun_prop)

theorem accumulated_measurable (N : ℝ≥0)
    (h : ∀ x, Measurable (Function.uncurry (f x))) :
    Measurable (accumulated N f) :=
  Measurable.lintegral_prod_right (Measurable.tsum h)

theorem totalWeight_measurable (e : Experiment) (N : ℝ≥0) :
    Measurable (totalWeight e N) :=
  accumulated_measurable N (weight_measurable e N)

theorem totalWeight_integral (e : Experiment) (N : ℝ≥0) :
    (∫⁻ y, totalWeight e N y ∂law) = Experiment.weightMass N e.combined := by
  unfold totalWeight accumulated
  rw [lintegral_lintegral_swap (Measurable.tsum
      (weight_measurable e N)).aemeasurable,Experiment.weightMass_eq _ e.combined_measurable,
    Marks.time_law,Measure.lintegral_bind (Marks.measurable_cutsLaw _).aemeasurable
      (Measurable.tsum fun z => (e.combined_measurable z).ennreal_ofReal).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact (split_law N ha).lintegral_comp
    (Measurable.tsum fun z => (e.combined_measurable z).ennreal_ofReal)

theorem accumulated_square (hf : ∀ x, Measurable (Function.uncurry (f x))) {g : ℤ → ℝ≥0∞}
    (h : ∀ a ∈ Set.Ioc (0:ℝ) N, ∀ x, (∫⁻ y, f x y a ^ 2 ∂law) ≤ g x ^ 2) :
    (∫⁻ y, accumulated N f y ^ 2 ∂law) ≤ ((∑' x, g x) * N) ^ 2 := by
  have h₁ (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) N) :
      (∫⁻ y, (∑' x, f x y a) ^ 2 ∂law) ≤ (∑' x, g x) ^ 2 := by
    simp_rw [← lintegral_count]
    exact square_minkowski (measurable_from_prod_countable_left fun x =>
      (hf x).of_uncurry_right) (measurable_of_countable g) (ae_of_all _ (h a ha))
  have h₂ := square_minkowski (μ := law) (ν := volume.restrict (Set.Ioc (0:ℝ) N))
    (f := fun y a => ∑' x, f x y a) (Measurable.tsum hf)
      (g := fun _ => ∑' x, g x) measurable_const
      ((ae_restrict_mem measurableSet_Ioc).mono h₁)
  simpa [accumulated,Real.volume_Ioc] using h₂

end Annulus

end Coordinates

end Response

end
end KPZ
