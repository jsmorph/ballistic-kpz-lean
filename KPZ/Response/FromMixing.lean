module

public import KPZ.Response.CurrentUniqueness
public import KPZ.Response.FromBlocks
public import KPZ.Response.VarianceRate

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Response

variable {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}

theorem StandardLaw.variance_rate_of_mixing (h : StandardLaw ν)
    (hν : GOERightTail (ν : Measure ℝ)) (hk : LocalKernel 0.99) (hV : 0 < V) (hD : 0 < D)
    (hρ : StationarySlopes ρ) (hp : ProfileMoments ρ) (hm : MixedPrices (stationaryLaw ρ))
    (hs : EndpointMixing (stationaryLaw ρ)) (hj : JointLimits V D) :
    VarianceRate (stationaryLaw ρ) V := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk.estimates_of_fixed
  have hd := hp.diffusive hj hV hD hg
  have ht := stationaryLaw_translate hρ
  obtain ⟨U,hu⟩ := hm.variance_rate hg hd ht
  have hc := gaussian_prices hρ hg hd hm (hs.square_blocks hd ht hu)
  have hw := hj.width_upper hV
  obtain ⟨c,hc₀,hc₁,hcost⟩ := h.path_cost_tails hν hk
  have hl (W : ℝ≥0) := (diffusive_walk W).localized (translate_law W) hw hc₀ hc₁ hcost
  obtain ⟨L,hL,hf'⟩ := flat_mean_limit h hν hg hf
  have he := current_unique hL hf' (hl U) (hl V)
    (hc.current hρ hw (hl U) (hd.localized ht hw hc₀ hc₁ hcost)) (hj.current (hl V))
  exact he ▸ hu

theorem StandardLaw.flat_law_of_mixing (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν)
    (hν : GOERightTail (ν : Measure ℝ)) (hk : LocalKernel 0.99)
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hp : ProfileMoments ρ) (hm : MixedPrices (stationaryLaw ρ))
    (hs : EndpointMixing (stationaryLaw ρ)) (hj : JointLimits V D) : FlatOnePointLaw := by
  have hg := (h.pressure_of_kernel hν hk.estimates_of_fixed).1
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  have hv := h.variance_rate_of_mixing hν hk hV hd hρ hp hm hs hj
  exact h.flat_law_of_blocks hgoe hν hk hV hD hρ hp hm
    (hs.square_blocks (hp.diffusive hj hV hd hg) (stationaryLaw_translate hρ) hv) hj

end Calibration

end
end KPZ
