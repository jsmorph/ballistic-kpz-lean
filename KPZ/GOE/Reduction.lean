module

public import KPZ.GOE.Moments
public import KPZ.Intrinsic.Meeting
public import KPZ.Slabs.Rate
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
  have hd : 0 < D := NNReal.coe_pos.mp (by rw [hD]; positivity)
  obtain ⟨K,_,hK,_,hw⟩ := hj.width_comparison hV hd beta_growth
  have hm := common_endpoints hζ
  have hp := flat_oscillation angular_contraction Centered.tail beta_growth superlinear_loss
  have htr := he.trials Centered.tail (by linarith)
  have hx := htr.relative.absolute hζ hζ' hm hp beta_growth hK (hw.mono fun _ h => h.1)
  exact hl.flat_law_of_exchange h.identify h.tail angular_contraction beta_growth
    Centered.tail hV hD hρ hζ hζ' hx hm hj

theorem MatrixLimit.of_comparison (h : MatrixLimit)
    {V D : ℝ≥0} (hV : 0 < V) (hc : Slabs.ComparisonRate h.limit D)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) (he : LocalExchange ζ)
    (hj : JointLimits V D) : FlatOnePointLaw := by
  obtain ⟨hl,hD⟩ := hc.standard h.tail
  exact h.flat_law hl hV hD hζ hζ' he hj

end
end KPZ.GOE
