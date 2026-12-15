module

public import KPZ.FlatProfile.Rounding

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℝ≥0 → ℝ} {k : ℝ≥0 → ℕ} {b c : ℝ}


theorem joint_real_intrinsic
    (hp : Tendsto PointSource.deposition atTop (𝓝 P)) :
    TendstoInDistribution
      (fun t => realJoint t ((12:ℝ)^(1/6:ℝ)*spatialWidth t) (cubeScale 12 * beta t))
      atTop limit (fun _ => process) (P : Measure Passage) := by
  obtain ⟨_,_,_,b,c,_,_,_,hb,hc,_,_,_,_,_,hh,hw,_⟩ := fixed_units
  exact real_of_integer hb hc hh hw (joint_intrinsic (k := id) tendsto_id hp)

theorem joint_real_fixed
    (hp : Tendsto PointSource.deposition atTop (𝓝 P)) (hb : 0 < b) (hc : 0 < c)
    (hh : Tendsto (fun t : ℝ≥0 => cubeScale 12 * beta t / cubeScale t) atTop (𝓝 c))
    (hw : Tendsto (fun t : ℝ≥0 => (12:ℝ)^(1/6:ℝ)*spatialWidth t / (t:ℝ)^(2/3:ℝ))
      atTop (𝓝 b)) :
    TendstoInDistribution (fun t => realJoint t (b*(t:ℝ)^(2/3:ℝ)) (c*cubeScale t))
      atTop limit (fun _ => process) (P : Measure Passage) := by
  obtain ⟨ha,hs⟩ := ratios hb hc hh hw
  refine real_of_integer hb hc ?_ ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mul_div_cancel_right₀ c (cubeScale_pos ht).ne').symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mul_div_cancel_right₀ b (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _).ne').symm
  simpa only [id_eq,NNReal.coe_natCast] using
    joint_fixed (k := id) (P := P) (W := fun n => b*(n:ℝ)^(2/3:ℝ))
      (A := fun n => c*cubeScale n) tendsto_id hp ha hs

variable (h : TendstoInDistribution (fun t => realJoint t (W t) (A t))
    atTop limit (fun _ => process) (P : Measure Passage))

include h in
theorem interpolated :
    TendstoInDistribution (fun t => realInterpolated t (W t) (A t))
      atTop limit (fun _ => process) (P : Measure Passage) :=
  h.continuous_comp (g := fun u : Triple => extend (u.1,u.2.1))
    (continuous_extend.comp (continuous_fst.prodMk continuous_snd.fst))

private theorem from_timeline {X : ℝ≥0 → Slice → Line} {Y : Passage → Line}
    (hm : ∀ t, AEMeasurable (X t) (clocks t))
    (ht : TendstoInDistribution (fun t => X t ∘ realClocks t) atTop Y
      (fun _ => process) (P : Measure Passage)) :
    TendstoInDistribution X atTop Y clocks (P : Measure Passage) := by
  refine ⟨hm,ht.aemeasurable_limit,ht.tendsto.congr ?_⟩
  intro t
  apply ProbabilityMeasure.toMeasure_injective
  change process.map (X t ∘ realClocks t) = (clocks t).map (X t)
  rw [← (realClocks_law t).map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable (by rw [(realClocks_law t).map_eq]; exact hm t)
    (realClocks_law t).measurable.aemeasurable).symm

include h in
theorem flat_profile :
    TendstoInDistribution (fun t => realProfile t (W t) (A t))
      atTop (Transition.output unitTime 0) clocks (P : Measure Passage) :=
  from_timeline (fun _ => (measurable_realProfile _ _ _).aemeasurable)
    (h.continuous_comp (g := fun u : Triple => u.2.1) continuous_snd.fst)

include h in
theorem point_profile :
    TendstoInDistribution (fun t => PointSource.parabolic ∘ realPoint t (W t) (A t))
      atTop (PointSource.parabolic ∘ Flat.row unitTime) clocks (P : Measure Passage) :=
  from_timeline (fun _ => PointSource.continuous_parabolic.measurable.comp_aemeasurable
    (aemeasurable_realPoint _ _ _ _))
    (h.continuous_comp (g := fun u : Triple => u.2.2) continuous_snd.snd)

end

end KPZ.FlatProfile
