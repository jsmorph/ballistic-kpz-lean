module

public import KPZ.TiltLaw.Additive
public import KPZ.Drift.Parabola

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

theorem linear (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) : ∃ j, LinearCurrent σ ν j :=
  ⟨fun p => mean σ ν p unitTime,fun τ p =>
    additive _ (mean_add hρ hl h hV p) (mean_bounded hρ hl p) τ⟩

theorem quadratic (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) :
    LinearCurrent σ ν (fun p => p^2/4) ∧ CostLimit κ squareCost ∧
    (∀ τ : Time, A₀ τ * τ.val = (W₀ τ)^2) ∧ Canonical A₀ W₀ := by
  obtain ⟨j,hj⟩ := linear hρ hl h hV
  obtain ⟨he,hd,hr,hc⟩ := parabola hρ hl h hV hj
  exact ⟨(show j = fun p => p^2/4 from funext he) ▸ hj,hd,hr,hc⟩

end
end KPZ.TiltLaw
