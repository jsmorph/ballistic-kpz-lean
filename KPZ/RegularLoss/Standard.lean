module

public import KPZ.RegularLoss.Coefficient
public import KPZ.StationaryLimit.Mean

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real Asymptotics
open scoped NNReal
open Equilibrium Profiles Calibration

noncomputable section

variable {ρ : ProbabilityMeasure Profile}

/-- Theorem 33.1, including existence of the two amplitude limits. -/
theorem theorem_33_1 (hρ : StationarySlopes ρ) :
    StandardLaw GOE.tracyWidom ∧ RegularLoss ∧
      (∀ u : ℝ, 0 < u → Tendsto (fun m : ℕ => c ρ ⌊u*m⌋₊ / c ρ m) atTop (𝓝 √u)) ∧
      ∃ V χ : ℝ, 0 < V ∧ 0 < χ ∧
        Tendsto (fun m : ℕ => π * (c ρ m)^2 / (2*m)) atTop (𝓝 V) ∧
        Tendsto (fun z => loss z / z^2) (𝓝[≠] 0) (𝓝 χ) ∧
        FlatLimit cubeScale ((V^2/(16*χ))^(1/3:ℝ)) GOE.tracyWidom := by
  obtain ⟨ζ,hζ,hζ',he⟩ := Encounter.local_exchange Response.Coordinates.Shell.meeting
  obtain ⟨_,_,_,hb⟩ := Brownian.from_local hρ hζ hζ' he
  have hs := (Drift.comparison_rate hρ hb (Flat.identify Triangle.reference hρ)
    GOE.tracyWidom_tail).1.standard GOE.tracyWidom_tail
  obtain ⟨V,_,χ,a,hV,_,hχ,ha,_,ha₃,hv,_,hd,hl⟩ := loss_coefficient
  have hv' := StationaryLimit.variance_rate hρ (hv ρ hρ)
  refine ⟨hs.1,regular_loss,fun _ hu => StationaryLimit.c_regular hρ hV hv' hu,
    V,χ,NNReal.coe_pos.mpr hV,hχ,StationaryLimit.c_variance hρ hV hv',hd,?_⟩
  rw [← ha₃,← Real.rpow_natCast_mul ha.le]
  norm_num
  exact hl

theorem flat_limit_of_spatial_limits (hρ : StationarySlopes ρ) {V χ : ℝ}
    (hv : Tendsto (fun m : ℕ => π * (c ρ m)^2 / (2*m)) atTop (𝓝 V))
    (hd : Tendsto (fun z => loss z / z^2) (𝓝[≠] 0) (𝓝 χ)) :
    FlatLimit cubeScale ((V^2/(16*χ))^(1/3:ℝ)) GOE.tracyWidom := by
  obtain ⟨_,_,_,_,_,_,_,hv',hd',hl⟩ := theorem_33_1 hρ
  rwa [tendsto_nhds_unique hv hv',tendsto_nhds_unique hd hd']

theorem remark_36_2 (hρ : StationarySlopes ρ) :
    let V (m : ℕ) := π * (c ρ m)^2 / (2*m)
    let χ (n : ℝ≥0) := loss (angularWidth n) / angularWidth n^2
    (fun n : ℝ≥0 => sigma n ^ 3 / (n * (lawVariance GOE.tracyWidom)^(3/2:ℝ)))
      ~[atTop] (fun n => V ⌊spatialWidth n⌋₊ ^ 2 / (16 * χ n)) := by
  intro V χ
  obtain ⟨U,_,d,a,hU,_,hd,ha,_,ha₃,hu,_,hd',hl⟩ := loss_coefficient
  have hm : Tendsto (fun n => V ⌊spatialWidth n⌋₊) atTop (𝓝 (U:ℝ)) :=
    (StationaryLimit.c_variance hρ hU (StationaryLimit.variance_rate hρ (hu ρ hρ))).comp
      (tendsto_nat_floor_atTop.comp (spatialWidth_tendsto Fields.beta_growth))
  have hx : Tendsto χ atTop (𝓝 d) :=
    hd'.comp (regular_loss.angular_tendsto.mono_right (nhdsGT_le_nhdsNE 0))
  have hr := (hm.pow 2).div (hx.const_mul 16) (by positivity)
  rw [← ha₃] at hr
  have ht := ((hl.deviation_ratio ha).pow 3).div hr (by positivity)
  rw [div_self (by positivity)] at ht
  apply isEquivalent_of_tendsto_one
  refine ht.congr fun n => ?_
  have hp := GOE.tracyWidom_variance
  have he : (√(lawVariance GOE.tracyWidom))^3 =
      (lawVariance GOE.tracyWidom)^(3/2:ℝ) := by
    rw [sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  simp only [Pi.div_apply]
  congr 1
  rw [div_pow,cubeScale_cube,deviationScale,div_pow,he,div_div,mul_comm _ (n:ℝ)]
  rfl

end
end KPZ
