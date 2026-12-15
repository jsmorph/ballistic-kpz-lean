module

public import KPZ.PointSource.Wedge
public import KPZ.OnePoint.Units

@[expose] public section

namespace KPZ.PointSource

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Profiles Interpolation Intrinsic Geodesics KPZDirectedLandscape
open Intervals

variable {n : ℕ} {w w' α α' b c : ℝ}

theorem dilation_profile (hw : 0 < w) (hα : 0 < α) (hα' : 0 < α') (ω : Slice) :
    dilation (α/α') (w'/w) (profile n w α ω) = profile n w' α' ω := by
  ext x
  simp only [dilation_apply,profile,gridLine,ContinuousMap.coe_mk,← mul_assoc,
    mul_div_cancel₀ _ hw.ne',line,smul_eq_mul]
  field_simp

theorem dilation_law (hw : 0 < w) (hα : 0 < α) (hα' : 0 < α') :
    (profileLaw n w α).map (dilation (α/α') (w'/w)) = profileLaw n w' α' := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((clocks n).map (profile n w α)).map _ = (clocks n).map (profile n w' α')
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_dilation _ _).measurable.aemeasurable
    (aemeasurable_profile n w α)]
  congr 1
  exact funext (dilation_profile hw hα hα')

theorem change_units {ν : LineLaw} (hb : 0 < b) (hc : 0 < c)
    (hh : Tendsto (fun t : ℝ≥0 => cubeScale 12 * beta t / cubeScale t) atTop (𝓝 c))
    (hw : Tendsto (fun t : ℝ≥0 => (12:ℝ)^(1/6:ℝ)*spatialWidth t / (t:ℝ)^(2/3:ℝ))
      atTop (𝓝 b))
    (hl : Tendsto (fun n => (deposition n).map (Flat.fromPoint unitTime 0 0))
      atTop (𝓝 ν)) :
    Tendsto (fun n => profileLaw n (b*(n:ℝ)^(2/3:ℝ)) (c*cubeScale n)) atTop (𝓝 ν) := by
  let W (n : ℕ) := (12:ℝ)^(1/6:ℝ)*spatialWidth n
  let A (n : ℕ) := cubeScale 12 * beta n
  have hv : Tendsto (fun n => profileLaw n (W n) (A n)) atTop (𝓝 ν) := by
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (profile_law hn _ _).symm
  have ht : Tendsto (fun n : ℕ => A n / (c * cubeScale n)) atTop (𝓝 1) := by
    have h := (hh.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).div_const c
    rw [div_self hc.ne'] at h
    exact h.congr fun n => by simp only [Function.comp_apply,A,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  have hs : Tendsto (fun n : ℕ => b*(n:ℝ)^(2/3:ℝ) / W n) atTop (𝓝 1) := by
    have h := ((hw.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).inv₀ hb.ne').const_mul b
    rw [mul_inv_cancel₀ hb.ne'] at h
    exact h.congr fun n => by
      simp only [Function.comp_apply,W,inv_div,NNReal.coe_natCast]
      rw [mul_div_assoc]
  refine (tendsto_dilation hv ht hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact dilation_law (mul_pos (by positivity) (spatialWidth_pos (by positivity)))
    (mul_pos (cubeScale_pos (by norm_num)) (beta_pos _))
    (mul_pos hc (cubeScale_pos (by positivity)))


def parabolic (f : Line) : Line :=
  ⟨fun y => f y + y^2, by fun_prop⟩

@[fun_prop] theorem continuous_parabolic : Continuous parabolic := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.eval continuous_snd).add (continuous_snd.pow 2)

open Response (walk stationaryLaw)

theorem fixed :
    ∃ (V : ℝ≥0) (a b c : ℝ) (ν : LineLaw),
      0 < V ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ b = 2*c^2/V ∧ a = c / cubeScale 4 ∧
      (∀ ρ, StationarySlopes ρ →
        Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) ∧
      FlatLimit cubeScale a GOE.tracyWidom ∧
      Tendsto (fun n => profileLaw n (b*(n:ℝ)^(2/3:ℝ)) (c*cubeScale n)) atTop (𝓝 ν) ∧
      Tendsto (fun n => (ReferenceCompact.law n).map (Flat.fromPoint unitTime 0 0))
        atTop (𝓝 ν) ∧
      TendstoInDistribution
        (fun n => parabolic ∘ profile n (b*(n:ℝ)^(2/3:ℝ)) (c*cubeScale n))
        atTop parabolic (fun n => clocks n) (ν : Measure Line) := by
  obtain ⟨V,_,a,b,c,hV,_,ha,hb,hc,_,h₁,h₂,hv,_,hh,hw,hl,_⟩ := fixed_units
  obtain ⟨Q,_,_,_,hQ⟩ := point_source
  obtain ⟨hd,he⟩ := hQ unitTime 0 0
  let ν := Q.map (Flat.row unitTime)
  have ht := change_units hb hc hh hw hd
  refine ⟨V,a,b,c,ν,hV,ha,hb,hc,h₁,h₂,hv,hl,ht,he,?_⟩
  have hf : TendstoInDistribution (fun n => profile n (b*(n:ℝ)^(2/3:ℝ)) (c*cubeScale n))
      atTop id (fun n => clocks n) (ν : Measure Line) := by
    refine ⟨fun _ => aemeasurable_profile _ _ _,measurable_id.aemeasurable,?_⟩
    change Tendsto (fun n => profileLaw n (b*(n:ℝ)^(2/3:ℝ)) (c*cubeScale n))
      atTop (𝓝 (ν.map id))
    rw [show ν.map id = ν by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]]
    exact ht
  exact hf.continuous_comp continuous_parabolic

end
end KPZ.PointSource
