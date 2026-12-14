module

public import KPZ.Equilibrium.Current

@[expose] public section

namespace KPZ

open MeasureTheory Equilibrium
open scoped NNReal
noncomputable section

structure StationarySlopes (π : ProbabilityMeasure Profile) : Prop where
  translation (a : ℤ) : MeasurePreserving (shift a) (π : Measure Profile) (π : Measure Profile)
  reflection (a : ℤ) : MeasurePreserving (reflect a) (π : Measure Profile) (π : Measure Profile)
  stationary (t : ℝ≥0) :
    MeasurePreserving (fun p : Profile × Slice => advance p.1 p.2)
      ((π : Measure Profile).prod (clocks t)) (π : Measure Profile)
  integrable (i : ℤ) : Integrable (fun y => (y i : ℝ)) (π : Measure Profile)
  centered (i : ℤ) : (∫ y, (y i : ℝ) ∂(π : Measure Profile)) = 0
  growth_integrable (i : ℤ) (t : ℝ≥0) :
    Integrable (fun p => rise i p.1 p.2) ((π : Measure Profile).prod (clocks t))
  growth (i : ℤ) (t : ℝ≥0) :
    (∫ p, rise i p.1 p.2 ∂(π : Measure Profile).prod (clocks t)) = speed * t

/-- Theorem 6.1.  The stationary gradients are invariant under every fixed time interval. -/
theorem stationary_slopes : ∃ π : ProbabilityMeasure Profile, StationarySlopes π := by
  obtain ⟨π,_,h⟩ := exists_limit
  exact ⟨π,h.shift,h.reflect,h.stationary,h.integrable_slope,h.zero_slope,
    fun i t => (h.growth_upper t i).1,h.current_eq⟩

end
end KPZ
