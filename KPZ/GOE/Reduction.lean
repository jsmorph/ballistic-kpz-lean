module

public import KPZ.GOE.Moments
public import KPZ.Response.FromTrials

@[expose] public section

namespace KPZ.GOE

open MeasureTheory Calibration Fields Response Real
open scoped NNReal
noncomputable section

theorem MatrixLimit.flat_law (h : MatrixLimit) (hl : StandardLaw h.limit)
    (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    {V D : ℝ≥0} (hV : 0 < V) (hD : (D:ℝ) = 4 * √3)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : ExchangeTrials ζ)
    (hm : SingletonMeeting (ζ/(2+2*ζ))) (hj : JointLimits V D) : FlatOnePointLaw := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  exact hl.flat_law_of_trials h.identify h.tail ha hg hc hV hD hρ hζ hζ' he hm hj

end
end KPZ.GOE
