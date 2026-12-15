module

public import KPZ.Fields.ScaleReduction
public import KPZ.RoadLower.Theorem

@[expose] public section

namespace KPZ.Fields

open Filter Calibration Contact
noncomputable section

theorem scales : BetaGrowth ∧ AngularContraction ∧
    ∃ α K : ℝ, 0 < α ∧ α < 1/2 ∧ 1 ≤ K ∧
      ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) :=
  scales_of_lower (KPZ.RoadLower.road_lower quarter_loss)

theorem beta_growth : BetaGrowth := scales.1

theorem angular_contraction : AngularContraction := scales.2.1

theorem envelope_bound :
    ∃ α K : ℝ, 0 < α ∧ α < 1/2 ∧ 1 ≤ K ∧
      ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) :=
  scales.2.2

end
end KPZ.Fields
