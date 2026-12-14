module

public import KPZ.Calibration.Reduction
public import KPZ.Response.Doubling
public import KPZ.Response.SpatialCoefficient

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

/-- The two scale limits in (sr-fixed), including the same coefficient in the
limit of the Gaussian response and in the one-point law. -/
theorem StandardLaw.fixed_scales {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hp : GaussianPrices ρ V) (hj : JointLimits V D)
    (hB : Localized (walkLaw V)) (hH : Localized (stationaryLaw ρ)) :
    ∃ κ a : ℝ, 0 < κ ∧ 0 < a ∧ a^3 = κ * (V:ℝ)^2 / 8 ∧
      Tendsto (fun n : ℕ => response V n / (n:ℝ)) atTop (𝓝 κ) ∧
      Tendsto (fun t : ℝ≥0 => beta t^3 / (t:ℝ)) atTop (𝓝 (κ * (V:ℝ)^2 / 24)) ∧
      Tendsto (fun t : ℝ≥0 => spatialWidth t / (t:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (4*√3 / V * (κ * (V:ℝ)^2 / 24)^(2/3:ℝ))) ∧
      FlatLimit cubeScale a ν := by
  obtain ⟨hg,hf⟩ := h.pressure_of_kernel hν hk.estimates_of_fixed
  have hs := h.subsequences hν hg hf
  have hb := regular_beta hg (fun _ hz => hs.pressure hg hf hν hz)
  have ha := hj.response_asymptotic hV hD hB
  obtain ⟨δ,C,hδ,hC,hd⟩ := response_double hV hρ hp (hj.width_upper hV) hB hH
  have hv := NNReal.coe_pos.mpr hV
  obtain ⟨κ,hκ,hl,ht⟩ := scale_limit beta (response V) hv hC hδ
    (fun t _ => beta_pos t) (fun _ hx _ _ hxy => beta_mono (zero_lt_one.trans_le hx) hxy) hb ha hd
  obtain ⟨a,hap,he,hu⟩ := intrinsic_factor (by positivity) (fun t _ => beta_pos t) ht
  refine ⟨κ,a,hκ,hap,he.trans (by ring),hl,ht,?_,?_⟩
  · rw [← hD]
    exact hj.spatial_coefficient hV hg.tendsto (by positivity) ht
  · have hn : ∀ᶠ t in atTop, intrinsic beta t ≠ 0 := Eventually.of_forall fun t =>
      (mul_pos (cubeScale_pos (by norm_num : (0:ℝ≥0) < 3)) (beta_pos t)).ne'
    simpa using (h.intrinsic_limit hν hg hf).rescale hn hu

theorem StandardLaw.flat_law_of_joint {ν : ProbabilityMeasure ℝ}
    (h : StandardLaw ν) (hgoe : IsTracyWidomGOE ν) (hν : GOERightTail (ν : Measure ℝ))
    (hk : LocalKernel 0.99) {ρ : ProbabilityMeasure Equilibrium.Profile} {V D : ℝ≥0}
    (hV : 0 < V) (hD : (D:ℝ) = 4 * √3) (hρ : StationarySlopes ρ)
    (hp : GaussianPrices ρ V) (hj : JointLimits V D)
    (hB : Localized (walkLaw V)) (hH : Localized (stationaryLaw ρ)) :
    FlatOnePointLaw := by
  obtain ⟨_,a,_,ha,_,_,_,_,hl⟩ := h.fixed_scales hν hk hV hD hρ hp hj hB hH
  exact ⟨speed_pos,a,ν,ha,hgoe,variance_positive hν (h.limit.finite 2),hl⟩

end Calibration

end
end KPZ
