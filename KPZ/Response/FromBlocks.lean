module

public import KPZ.Response.ProfileMoments
public import KPZ.Response.Replacement

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Response

theorem StandardLaw.flat_law_of_blocks {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hp : ProfileMoments ρ) (hm : MixedPrices (stationaryLaw ρ))
    (hs : SquareBlocks (stationaryLaw ρ) V) (hj : JointLimits V D) : FlatOnePointLaw := by
  have hg := (h.pressure_of_kernel hν hk.estimates_of_fixed).1
  have hd := hp.diffusive hj hV (NNReal.coe_pos.mp (by rw [hD]; positivity)) hg
  exact h.flat_law_of_diffusive hgoe hν hk hV hD hρ
    (gaussian_prices hρ hg hd hm hs) hj hd

end Calibration

end
end KPZ
