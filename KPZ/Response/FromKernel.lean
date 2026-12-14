module

public import KPZ.Response.Reduction
public import KPZ.Response.LocalizationProof

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

open Response

variable {ν : ProbabilityMeasure ℝ}

theorem StandardLaw.path_cost_tails (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ PathCostTails c := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk.estimates_of_fixed
  have hs := h.subsequences hν hg hf
  have h₂ : (0:ℝ≥0) < 2 := by norm_num
  have hb := regular_beta hg (fun _ hz => hs.pressure hg hf hν hz) 2 h₂
  have hc : 5/4 < cubeScale 2 := by
    by_contra! h'
    have hu := pow_le_pow_left₀ (cubeScale_pos h₂).le h' 3
    rw [cubeScale_cube] at hu
    norm_num at hu
  apply Response.path_cost_tails hk.estimates_of_fixed
  filter_upwards [hb.eventually (lt_mem_nhds hc)] with t ht
  rw [lt_div_iff₀ (beta_pos t),two_mul] at ht
  linarith

theorem StandardLaw.flat_law_of_diffusive (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν)
    (hν : GOERightTail (ν : Measure ℝ)) (hk : LocalKernel 0.99)
    {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hp : GaussianPrices ρ V) (hj : JointLimits V D) (hS : Diffusive (stationaryLaw ρ)) :
    FlatOnePointLaw := by
  obtain ⟨c,hc,hc',ht⟩ := h.path_cost_tails hν hk
  have hw := hj.width_upper hV
  exact h.flat_law_of_joint hgoe hν hk hV hD hρ hp hj
    ((diffusive_walk V).localized (translate_law V) hw hc hc' ht)
    (hS.localized (stationaryLaw_translate hρ) hw hc hc' ht)

end Calibration

end
end KPZ
