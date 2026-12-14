module

public import KPZ.Response.CommonTerminal
public import KPZ.Response.FromExchange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Fields Response

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile}
  {V D : ℝ≥0} {ζ : ℝ}

theorem StandardLaw.flat_law_of_meeting (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : ScalarExchange ζ)
    (hm : SingletonMeeting (ζ/(2+2*ζ))) (hj : JointLimits V D) : FlatOnePointLaw := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  have hs := (hj.relative_width hV hd hg).superlinear ha
  exact h.flat_law_of_exchange hgoe hν ha hg hc hV hD hρ hζ hζ' he
    (hm.common hζ ha hc hg hs) hj

end Calibration

end
end KPZ
