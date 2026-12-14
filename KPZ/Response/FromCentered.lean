module

public import KPZ.Response.FromMixedPrices
public import KPZ.Response.LossGrowth
public import KPZ.Fields.Moments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Response Fields

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}

theorem StandardLaw.profile_moments (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) (hc : Fields.CenteredTail) (hV : 0 < V) (hD : 0 < D)
    (hρ : StationarySlopes ρ) (hj : JointLimits V D) : ProfileMoments ρ := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk.estimates_of_fixed
  have hs := h.subsequences hν hg hf
  have ha := hj.angular_contraction hV hD hg (regular_beta hg (fun _ hz => hs.pressure hg hf hν hz))
  exact Fields.profile_moments hρ ha hc hg ((hj.relative_width hV hD hg).superlinear ha)

theorem StandardLaw.flat_law_of_centered (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) (hc : Fields.CenteredTail) (hV : 0 < V) (hD : (D:ℝ) = 4 * √3)
    (hρ : StationarySlopes ρ) (hm : MixedPrices (stationaryLaw ρ))
    (hj : JointLimits V D) : FlatOnePointLaw := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  exact h.flat_law_of_mixed_prices hgoe hν hk hV hD hρ
    (h.profile_moments hν hk hc hV hd hρ hj) hm hj

theorem StandardLaw.flat_law_of_growth (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (ha : AngularContraction) (hg : BetaGrowth) (hc : Fields.CenteredTail)
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hm : MixedPrices (stationaryLaw ρ)) (hj : JointLimits V D) : FlatOnePointLaw :=
  h.flat_law_of_centered hgoe hν (local_of_growth ha hc hg (by norm_num)) hc hV hD hρ hm hj

end Calibration

end
end KPZ
