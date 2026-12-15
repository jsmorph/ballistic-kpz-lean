-- Modified for ballistic-kpz-lean: use Mathlib 4.36's uniform measure on the finite label set.
module

public import KPZDirectedLandscape.TASEP.Config.Attempt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.List.OfFn

/-!
# The finite TASEP transition law

The rate-one right-attempt clocks of MQR §2 give a Poisson count with rate
parameter `N * t` and, conditional on that count, independent uniform labels.
Applying the exclusion rule at each attempt gives the terminal configuration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

scoped instance uniform_label_probability (N : ℕ) [Nonempty (Fin N)] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin N))) := by
  constructor
  have hN : N ≠ 0 := Fin.pos_iff_nonempty.mpr inferInstance |>.ne'
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self (by exact_mod_cast hN : (N:ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _)]

/-- The transition law obtained by superposing the labelled attempt clocks. -/
noncomputable def law {N : ℕ} (t : ℝ≥0) (y : Config N) : Measure (Config N) := by
  classical
  exact if h : 0 < N then
    letI : Nonempty (Fin N) := ⟨⟨0, h⟩⟩
    Measure.sum fun k : ℕ =>
      poissonMeasure ((N : ℝ≥0) * t) {k} •
        (Measure.pi fun _ : Fin k => Measure.uniformOfFinset (Finset.univ : Finset (Fin N))).map
          (fun labels => (List.ofFn labels).foldl attempt y)
  else Measure.dirac y

end KPZDirectedLandscape.TASEP
