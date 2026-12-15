module

public import KPZ.Response.FromTrials
public import KPZ.Response.SingletonMeeting
public import KPZ.Response.WidthGrowth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Fields Response

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile}
  {V D : ℝ≥0} {ζ : ℝ}

theorem StandardLaw.flat_law_of_exchange_trials (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : ExchangeTrials ζ)
    (hj : JointLimits V D) : FlatOnePointLaw := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  have hs := (hj.relative_width hV hd hg).superlinear ha
  have hu := hj.beta_upper hV hd ha hg
  have hκ : ζ/(2+2*ζ) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hm := singleton_meeting ha hg hc hs hu (by positivity) hκ
  exact h.flat_law_of_trials hgoe hν ha hg hc hV hD hρ hζ hζ' he hm hj

end Calibration

end
end KPZ
