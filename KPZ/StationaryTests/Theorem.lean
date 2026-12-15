module

public import KPZ.StationaryTests.Martingale
public import KPZ.Triangle.Limit

@[expose] public section

namespace KPZ.StationaryTests

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Profiles Calibration Interpolation KPZDirectedLandscape
open Mixing (phase size)
open StationaryLimit (interval)
open Response (NormBound)
open scoped Intrinsic
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {m κ : ℕ → ℕ}
  {A W : Curve} {ν : FieldLaw} {ι : Type} {a b d : ℝ} {V : ℝ≥0}

/-- Proposition 20.3.  The variance bounds hold uniformly over intrinsic limits. -/
theorem proposition_20_3 (hρ : StationarySlopes ρ) :
    (SepTest ρ ↔ BrownianLimits ρ) ∧ BoundedRates ρ :=
  ⟨⟨fun h => h.brownian hρ,fun h => h.sep_test hρ⟩,bounded_rates hρ⟩

/-- Proposition 31.1.  The earlier intervals in the mean test may overlap. -/
theorem proposition_31_1 (hρ : StationarySlopes ρ) :
    MeanTest ρ ↔ SepTest ρ :=
  ⟨fun h => BrownianLimits.sep_test (h.brownian hρ) hρ,
    fun h => BrownianLimits.mean_test (h.brownian hρ) hρ⟩

theorem mean_iff_martingale (hρ : StationarySlopes ρ) :
    MeanTest ρ ↔ MartingaleLimits ρ :=
  ⟨fun h => BrownianLimits.martingale (h.brownian hρ),
    fun h => BrownianLimits.mean_test (h.brownian hρ) hρ⟩

theorem SepTest.standard (h : SepTest ρ) (hρ : StationarySlopes ρ) :
    StandardLaw GOE.tracyWidom :=
  ((Drift.comparison_rate hρ (h.brownian hρ) (Flat.identify Triangle.reference hρ)
    GOE.tracyWidom_tail).1.standard GOE.tracyWidom_tail).1

theorem MartingaleLimits.standard (h : MartingaleLimits ρ) (hρ : StationarySlopes ρ) :
    StandardLaw GOE.tracyWidom :=
  SepTest.standard ((proposition_31_1 hρ).mp ((mean_iff_martingale hρ).mpr h)) hρ

end
end KPZ.StationaryTests
