module

public import KPZ.Response.EndpointMixing
public import KPZ.Response.FromMixing

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Response

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}

theorem StandardLaw.endpoint_mixing (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) (hV : 0 < V) (hD : 0 < D) (hρ : StationarySlopes ρ)
    (hp : ProfileMoments ρ) (hj : JointLimits V D) : EndpointMixing (stationaryLaw ρ) := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk.estimates_of_fixed
  have hd := hp.diffusive hj hV hD hg
  have ht := stationaryLaw_translate hρ
  have hw := hj.width_upper hV
  have hs := h.subsequences hν hg hf
  have ha := hj.angular_contraction hV hD hg (regular_beta hg (fun _ hz => hs.pressure hg hf hν hz))
  obtain ⟨c,hc,hc',hcost⟩ := h.path_cost_tails hν hk
  have h0 := (diffusive_walk 0).localized (translate_law _) hw hc hc' hcost
  have h₁ := hd.coding ht hg hw hc hc' hcost hk ha (hd.localized ht hw hc hc' hcost) h0
  obtain ⟨_,hK,hk'⟩ := hj.width_lower hV hD hg
  exact h₁.endpoint_mixing hρ h0 hg hK hk'

theorem StandardLaw.flat_law_of_mixed_prices (h : StandardLaw ν)
    (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) (hV : 0 < V) (hD : (D:ℝ) = 4 * √3)
    (hρ : StationarySlopes ρ) (hp : ProfileMoments ρ) (hm : MixedPrices (stationaryLaw ρ))
    (hj : JointLimits V D) : FlatOnePointLaw := by
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  exact h.flat_law_of_mixing hgoe hν hk hV hD hρ hp hm (h.endpoint_mixing hν hk hV hd hρ hp hj) hj

end Calibration

end
end KPZ
