module

public import KPZ.Landscape
public import KPZ.AiryOne.Law
public import KPZ.PointSource.Airy
public import KPZ.FlatProfile.RealTime

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open Profiles Calibration Fields Intrinsic Geodesics KPZDirectedLandscape
noncomputable section

structure JointLimit (Q : FieldLaw) (W A : ℝ≥0 → ℝ) : Prop where
  landscape : IsDLLaw Q
  reference : Tendsto ReferenceCompact.law atTop (𝓝 Q)
  joint : TendstoInDistribution (fun t => FlatProfile.realJoint t (W t) (A t))
    atTop FlatProfile.limit (fun _ => Intervals.process) (Q : Measure Passage)
  interpolated : TendstoInDistribution (fun t => FlatProfile.realInterpolated t (W t) (A t))
    atTop FlatProfile.limit (fun _ => Intervals.process) (Q : Measure Passage)
  flat : Q.map (Transition.output unitTime 0) = AiryOne.law.map AiryOne.rescale
  point : Q.map (PointSource.parabolic ∘ Flat.row unitTime) = AiryTwo.law

namespace JointLimit

variable {P Q : FieldLaw} {U V W A : ℝ≥0 → ℝ}

theorem unique (hp : JointLimit P U V) (hq : JointLimit Q W A) : P = Q :=
  tendsto_nhds_unique hp.reference hq.reference

private theorem point_law (hQ : Laws.Limit Q) (ha : Reference.Approximation Q) :
    Q.map (PointSource.parabolic ∘ Flat.row unitTime) = AiryTwo.law := by
  have h := AiryTwo.of_exponential (PointSource.exponential_limit hQ ha unitTime 0 0)
  rw [← h.unique AiryTwo.law_cdf]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact (Measure.map_map PointSource.continuous_parabolic.measurable
    (Flat.continuous_row _).measurable).symm

theorem of_joint (hl : IsDLLaw Q) (hQ : Laws.Limit Q) (ha : Reference.Approximation Q)
    (hj : TendstoInDistribution (fun t => FlatProfile.realJoint t (W t) (A t))
      atTop FlatProfile.limit (fun _ => Intervals.process) (Q : Measure Passage)) :
    JointLimit Q W A := by
  have hg := FlatProfile.localized_intrinsic (k := id) tendsto_id (Landscape.deposition hQ ha)
  exact ⟨hl,Landscape.exponential hQ ha,hj,FlatProfile.interpolated hj,
    AiryOne.flat_law hg hl,point_law hQ ha⟩

end JointLimit

theorem theorem_40_1 :
    ∃ Q : FieldLaw, JointLimit Q (fun t => (12:ℝ)^(1/6:ℝ)*spatialWidth t)
      (fun t => cubeScale 12 * beta t) := by
  obtain ⟨Q,hl,hQ,_,ha⟩ := ReferenceCompact.exists_directed_landscape
  exact ⟨Q,JointLimit.of_joint hl hQ ha
    (FlatProfile.joint_real_intrinsic (Landscape.deposition hQ ha))⟩

open Response (walk stationaryLaw)

theorem joint_fixed_units :
    ∃ (Q : FieldLaw) (V : ℝ≥0) (κ a b c : ℝ), 0 < V ∧ 0 < κ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      c^3 = κ*(V:ℝ)^2/2 ∧ b = 2*c^2/V ∧ a = c / cubeScale 4 ∧
      (∀ ρ, StationarySlopes ρ →
        Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) ∧
      Tendsto (fun n : ℕ => deriv (deriv (ResponseTilt.expectedGain V n)) 0 / n)
        atTop (𝓝 κ) ∧ FlatLimit cubeScale a GOE.tracyWidom ∧
      JointLimit Q (fun t => (12:ℝ)^(1/6:ℝ)*spatialWidth t) (fun t => cubeScale 12 * beta t) ∧
      JointLimit Q (fun t => b*(t:ℝ)^(2/3:ℝ)) (fun t => c*cubeScale t) := by
  obtain ⟨V,κ,a,b,c,hV,hκ,ha,hb,hc,h₀,h₁,h₂,hv,hk,hh,hw,hf,_⟩ := fixed_units
  obtain ⟨Q,hl,hQ,_,hr⟩ := ReferenceCompact.exists_directed_landscape
  have ht := Landscape.deposition hQ hr
  exact ⟨Q,V,κ,a,b,c,hV,hκ,ha,hb,hc,h₀,h₁,h₂,hv,hk,hf,
    JointLimit.of_joint hl hQ hr (FlatProfile.joint_real_intrinsic ht),
    JointLimit.of_joint hl hQ hr (FlatProfile.joint_real_fixed ht hb hc hh hw)⟩

end
end KPZ
