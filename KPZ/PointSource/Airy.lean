module

public import KPZ.Corner.Limit
public import KPZ.AiryTwo.Fredholm
public import KPZ.PointSource.Units
public import KPZ.Profiles.Cdf

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields Profiles Interpolation Intrinsic Geodesics Intervals
noncomputable section

namespace AiryTwo

def Law (μ : LineLaw) : Prop :=
  ∀ ⦃r : ℕ⦄ (ξ : Fin r → ℝ), StrictMono ξ → ∀ b : Fin r → ℝ,
    (μ : Measure Line).real {f | ∀ i, f (ξ i) ≤ b i} = cdf ξ b

theorem Law.unique {μ ν : LineLaw} (hμ : Law μ) (hν : Law ν) : μ = ν :=
  cdf_ext fun ξ hξ b => (hμ ξ hξ b).trans (hν ξ hξ b).symm

open PointSource

theorem of_exponential {ν : LineLaw}
    (hl : Tendsto (fun n => (ReferenceCompact.law n).map (Flat.fromPoint unitTime 0 0))
      atTop (𝓝 ν)) :
    Law (ν.map parabolic) := by
  intro r ξ hξ b
  have hm : MeasurePreserving parabolic (ν : Measure Line) (ν.map parabolic) :=
    ⟨continuous_parabolic.measurable,rfl⟩
  rw [← hm.measureReal_preimage (measurable_cdf_event ξ b).nullMeasurableSet,
    cdf_eq ξ hξ b]
  refine Eq.trans ?_ (Corner.profile_cdf unitTime ν hl ξ hξ (fun i => b i - (ξ i)^2))
  congr 1
  ext f
  exact forall_congr' fun i => le_sub_iff_add_le.symm

theorem existsUnique : ∃! μ, Law μ := by
  obtain ⟨Q,_,_,_,hq⟩ := point_source
  have he : Law _ := of_exponential (hq unitTime 0 0).2
  exact ⟨_,he,fun _ h => h.unique he⟩

def law : LineLaw := existsUnique.exists.choose

theorem law_cdf : Law law := existsUnique.exists.choose_spec

end AiryTwo

namespace PointSource

def AiryLimit (w α : ℕ → ℝ) : Prop :=
  TendstoInDistribution (fun n => parabolic ∘ profile n (w n) (α n))
    atTop id (fun n => clocks n) (AiryTwo.law : Measure Line)

theorem airy_limit {w α : ℕ → ℝ} {ν : LineLaw}
    (hh : Tendsto (fun n => profileLaw n (w n) (α n)) atTop (𝓝 ν))
    (he : Tendsto (fun n => (ReferenceCompact.law n).map (Flat.fromPoint unitTime 0 0))
      atTop (𝓝 ν)) : AiryLimit w α := by
  have hl := AiryTwo.Law.unique (AiryTwo.of_exponential he) AiryTwo.law_cdf
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh continuous_parabolic
  rw [hl] at ht
  refine ⟨fun n => continuous_parabolic.measurable.comp_aemeasurable
    (aemeasurable_profile n _ _),measurable_id.aemeasurable,?_⟩
  change Tendsto _ atTop (𝓝 (AiryTwo.law.map id))
  rw [show AiryTwo.law.map id = AiryTwo.law by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id]
  refine ht.congr fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  exact AEMeasurable.map_map_of_aemeasurable continuous_parabolic.measurable.aemeasurable
    (aemeasurable_profile n (w n) (α n))

theorem airy_two :
    AiryLimit (fun n => (12:ℝ)^(1/6:ℝ)*spatialWidth n) (fun n => cubeScale 12 * beta n) := by
  obtain ⟨Q,_,_,_,hq⟩ := point_source
  obtain ⟨hd,he⟩ := hq unitTime 0 0
  refine airy_limit ?_ he
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (profile_law hn _ _).symm

open Response (walk stationaryLaw)

theorem airy_two_fixed :
    ∃ (V : ℝ≥0) (a b c : ℝ),
      0 < V ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ b = 2*c^2/V ∧ a = c / cubeScale 4 ∧
      (∀ ρ, StationarySlopes ρ →
        Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) ∧
      FlatLimit cubeScale a GOE.tracyWidom ∧
      AiryLimit (fun n => b*(n:ℝ)^(2/3:ℝ)) (fun n => c*cubeScale n) := by
  obtain ⟨V,a,b,c,ν,hV,ha,hb,hc,h₁,h₂,hv,hl,hd,he,_⟩ := fixed
  exact ⟨V,a,b,c,hV,ha,hb,hc,h₁,h₂,hv,hl,airy_limit hd he⟩

end PointSource
end
end KPZ
