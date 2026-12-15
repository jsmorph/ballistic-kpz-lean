module

public import KPZ.Triangle.Limit
public import KPZ.Response.NestTheorem

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real
open Calibration Fields Response
open scoped NNReal
noncomputable section

variable {ρ : ProbabilityMeasure Equilibrium.Profile}

theorem theorem_39_1 (hρ : StationarySlopes ρ) :
    ∃ (V : ℝ≥0) (κ a : ℝ), 0 < V ∧ 0 < κ ∧ 0 < a ∧ a^3 = κ * (V:ℝ)^2 / 8 ∧
      Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ)) ∧
      Tendsto (fun n : ℕ => response V n / (n:ℝ)) atTop (𝓝 κ) ∧
      Tendsto (fun t : ℝ≥0 => beta t^3 / (t:ℝ)) atTop (𝓝 (κ * (V:ℝ)^2 / 24)) ∧
      Tendsto (fun t : ℝ≥0 => spatialWidth t / (t:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (4*√3 / V * (κ * (V:ℝ)^2 / 24)^(2/3:ℝ))) ∧
      FlatLimit cubeScale a GOE.tracyWidom := by
  obtain ⟨ζ,hζ,hζ',he⟩ := Encounter.local_exchange Coordinates.Shell.meeting
  obtain ⟨V,hV,hv,hb⟩ := Brownian.from_local hρ hζ hζ' he
  obtain ⟨hc,hs⟩ := Drift.comparison_rate hρ hb (Flat.identify Triangle.reference hρ)
    GOE.tracyWidom_tail
  obtain ⟨hl,hD⟩ := hc.standard GOE.tracyWidom_tail
  have hd : 0 < Drift.standardRate := NNReal.coe_pos.mp (by rw [hD]; positivity)
  have hj := GaussianLimits.joint hρ hV hd hv hs
  have hk : LocalKernel 0.99 :=
    local_of_growth angular_contraction Centered.tail beta_growth (by norm_num)
  have hp : ProfileMoments ρ :=
    Fields.profile_moments hρ angular_contraction Centered.tail beta_growth superlinear_loss
  have hf := hp.diffusive hj hV hd beta_growth
  have ht := stationaryLaw_translate hρ
  have hr := hl.endpoint_mixing GOE.tracyWidom_tail hk hV hd hρ hp hj
  have hm' := Brownian.of_exchange hρ hζ hζ' he
  obtain ⟨L,hL,hu⟩ := Brownian.variance_upper hρ hm'
  have hg := gaussian_prices hρ beta_growth hf (hm'.mixed_prices hL hu)
    (hr.square_blocks hf ht hv)
  obtain ⟨c,hc₀,hc₁,hcost⟩ := hl.path_cost_tails GOE.tracyWidom_tail hk
  have hw := hj.width_upper hV
  obtain ⟨κ,a,hκ,ha,hcube,hk',hβ,hW,hlaw⟩ :=
    hl.fixed_scales GOE.tracyWidom_tail hk hV hD hρ hg hj
      ((diffusive_walk V).localized (translate_law V) hw hc₀ hc₁ hcost)
      (hf.localized ht hw hc₀ hc₁ hcost)
  refine ⟨V,κ,a,hV,hκ,ha,hcube,?_,hk',hβ,hW,hlaw⟩
  refine (Brownian.variance_limit hv).congr fun m => ?_
  rw [variance_eq_sub (Brownian.walk_two hρ m),stationaryLaw_centered hρ]
  simp [Brownian.varianceAt,spatialMoment]

end
end KPZ
