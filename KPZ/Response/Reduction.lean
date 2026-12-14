module

public import KPZ.Calibration.Reduction
public import KPZ.Response.Doubling

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Response

theorem StandardLaw.flat_law_of_response {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) {ρ : ProbabilityMeasure Equilibrium.Profile} {V : ℝ≥0}
    (hV : 0 < V) (hρ : StationarySlopes ρ) (hp : GaussianPrices ρ V) (hw : WidthUpper)
    (hB : Localized (walkLaw V)) (hH : Localized (stationaryLaw ρ))
    (ha : Tendsto (fun n : ℕ => response V n / beta n^3) atTop (𝓝 (24 / (V:ℝ)^2))) :
    FlatOnePointLaw := by
  obtain ⟨δ,C,hδ,hC,hd⟩ := response_double hV hρ hp hw hB hH
  exact h.flat_law_of_local hgoe hν hk (response V) (NNReal.coe_pos.mpr hV) hC hδ ha hd

end Calibration

end
end KPZ
