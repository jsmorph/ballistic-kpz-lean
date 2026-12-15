module

public import KPZ.Brownian.Width
public import KPZ.Delay.Theorem
public import KPZ.TiltLaw.Current

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium Drift KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {ζ : ℝ}

theorem from_local (hρ : StationarySlopes ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (h : Response.LocalExchange ζ) :
    ∃ V : ℝ≥0, 0 < V ∧ Response.VarianceRate (Response.stationaryLaw ρ) V ∧
      ∀ {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw}, Converges ρ κ A W σ ν →
        ∃ D : ℝ≥0, 0 < D ∧ Law σ D :=
  brownian_of_exchange hρ hζ hζ' h (Delay.lower_growth hρ)

theorem canonical_limits (hρ : StationarySlopes ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (h : Response.LocalExchange ζ) :
    ∃ V : ℝ≥0, 0 < V ∧ Response.VarianceRate (Response.stationaryLaw ρ) V ∧
      ∀ {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw}, Converges ρ κ A W σ ν →
        ∃ D : ℝ≥0, 0 < D ∧ Law σ D ∧
          Tendsto (fun j => spatialWidth (κ j)/beta (κ j)^2) atTop (𝓝 ((D:ℝ)/V)) ∧
          (∀ τ p, MeasurePreserving (TiltLaw.advance τ p) (σ.prod ν : Measure Pair) σ) ∧
          LinearCurrent σ ν (fun p => p^2/4) ∧ CostLimit κ squareCost ∧
          (∀ τ : Time, A τ * τ.val = (W τ)^2) ∧ Canonical A W := by
  obtain ⟨V,hV,hv,ht⟩ := from_local hρ hζ hζ' h
  refine ⟨V,hV,hv,fun hl => ?_⟩
  obtain ⟨D,hD,hd⟩ := ht hl
  exact ⟨D,hD,hd,width_ratio hρ hl hd hV hv,TiltLaw.stationary hρ hl hd hD,
    TiltLaw.quadratic hρ hl hd hD⟩

end
end KPZ.Brownian
