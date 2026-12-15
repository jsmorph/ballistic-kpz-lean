module

public import KPZ.GOE.Moments
public import KPZ.Centered.Theorem
public import KPZ.Response.LocalTrials
public import KPZ.Response.ExchangeReduction

@[expose] public section

namespace KPZ.GOE

open MeasureTheory Calibration Fields Response Real
open scoped NNReal
noncomputable section

theorem MatrixLimit.flat_law (h : MatrixLimit) (hl : StandardLaw h.limit)
    {V D : ℝ≥0} (hV : 0 < V) (hD : (D:ℝ) = 4 * √3)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : LocalExchange ζ)
    (hj : JointLimits V D) : FlatOnePointLaw := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  exact hl.flat_law_of_exchange_trials h.identify h.tail angular_contraction beta_growth
    Centered.tail hV hD hρ hζ hζ' (he.trials Centered.tail (by linarith)) hj

end
end KPZ.GOE
