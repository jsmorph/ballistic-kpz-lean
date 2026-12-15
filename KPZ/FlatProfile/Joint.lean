module

public import KPZ.FlatProfile.Capture
public import KPZ.FlatProfile.Weak

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Profiles Calibration Fields Interpolation Intrinsic Intervals Geodesics KPZDirectedLandscape
noncomputable section

variable {n m : ℕ} {w α R δ : ℝ} {η : Timeline} {P : FieldLaw}
  {W A : ℕ → ℝ} {k : ℕ → ℕ}

open Comparison.Endpoint
variable {B : ℝ}

private theorem bounded {K : Set ℝ} (hK : IsCompact K) :
    ∃ L : ℕ, ∀ x ∈ K, |x| ≤ L := by
  obtain ⟨r,hr⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨L,hL⟩ := exists_nat_ge r
  exact ⟨L,fun x hx => (hr x hx).trans hL⟩

theorem trim_limit {F : Passage} (h : localized unitTime (0,F)) :
    Tendsto (fun m => trim m F) atTop (𝓝 (Transition.output unitTime 0 F)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK V hV
  obtain ⟨L,hL⟩ := bounded hK
  obtain ⟨m,hm⟩ := h.stable L
  filter_upwards [eventually_ge_atTop m] with n hn y hy
  change (Transition.output unitTime 0 F y,restricted n unitTime (0,F) y) ∈ V
  rw [hm n hn y (hL y hy),← h.evolve_eq y]
  exact refl_mem_uniformity hV

theorem fixed_window (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => Spatial.layerLaw (k j) (W (k j)) (A (k j))) atTop (𝓝 P))
    (m : ℕ) :
    TendstoInDistribution
      (fun j => truncated m (W (k j)) ∘ Spatial.layer (k j) (W (k j)) (A (k j))) atTop
      (fun F => (F,trim m F)) (fun _ => process) (P : Measure Passage) := by
  let := UniformSpace.metricSpace Line
  let := TopologicalSpace.metrizableSpaceMetric Passage
  let f : C(ℝ × Passage, Passage × Line) :=
    ⟨fun p => (p.2,grid p.1 (trim m p.2)),continuous_snd.prodMk
      (continuous_grid.comp (continuous_fst.prodMk ((continuous_trim m).comp continuous_snd)))⟩
  have h := Profiles.moving hp (fun _ => Spatial.layer_law _ _ _) f
    ((width_large hs).comp hk).inv_tendsto_atTop
  have he : (fun F => f (0,F)) = (fun F => (F,trim m F)) := by
    funext F
    simp [f]
  rw [he] at h
  exact h

theorem observed_limit (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => Spatial.layerLaw (k j) (W (k j)) (A (k j))) atTop (𝓝 P))
    (hl : ∀ᵐ F ∂(P : Measure Passage), localized unitTime (0,F)) :
    TendstoInDistribution (fun j => observed (k j) (W (k j)) (A (k j))) atTop
      (fun F => (F,Transition.output unitTime 0 F)) (fun _ => process) (P : Measure Passage) := by
  let := UniformSpace.metricSpace Line
  let := TopologicalSpace.metrizableSpaceMetric Passage
  refine converge (fun _ => measurable_observed _ _ _)
    (fun m j => (continuous_truncated m _).measurable.comp (Spatial.layer_law _ _ _).measurable)
    (measurable_id.prodMk (Transition.measurable_output _ _)) ?_ (fixed_window hs hk hp) ?_
  · intro δ hδ
    obtain ⟨K,V,hK,hV,h⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff _).mp
      (Metric.dist_mem_uniformity (α := Line) hδ)
    have hu (f g : Line) (he : ∀ x ∈ K, f x = g x) : dist f g ≤ δ := by
      apply le_of_lt
      exact h (a := (f,g)) fun x hx => by
        change (f x,g x) ∈ V
        rw [he x hx]
        exact refl_mem_uniformity hV
    obtain ⟨L,hL⟩ := bounded hK
    filter_upwards [capture hs L hδ] with m hm
    filter_upwards [hk.eventually hm] with j hj
    refine hj.imp fun η he => ?_
    rw [Prod.dist_eq]
    refine max_le (by simpa [observed,truncated] using hδ.le) (hu _ _ ?_)
    exact fun x hx => he x (hL x hx)
  filter_upwards [hl] with F hF
  exact tendsto_const_nhds.prodMk_nhds (trim_limit hF)

theorem localizes (hs : Scales W A B) (ha : ∀ᶠ n in atTop, A n ≤ B*beta n)
    (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => Spatial.layerLaw (k j) (W (k j)) (A (k j))) atTop (𝓝 P)) :
    ∀ᵐ F ∂(P : Measure Passage), localized unitTime (0,F) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hp Spatial.continuous_reverseField
  have he (n : ℕ) : (Spatial.layerLaw n (W n) (A n)).map Laws.reverseField =
      Intrinsic.law n (W n) (A n) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Spatial.layerLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map Spatial.continuous_reverseField.measurable
        Spatial.continuous_reverseField.measurable]
    have hi : Laws.reverseField ∘ Laws.reverseField = id := by
      ext F p
      simp [Laws.reverseField,Laws.invert]
    rw [hi,Measure.map_id]
  simp only [he] at ht
  obtain ⟨r,hr,h⟩ := Free.coercive Centered.tail hs ha hk ht
  have hm : MeasurePreserving Laws.reverseField (P : Measure Passage) (P.map Laws.reverseField) :=
    ⟨Spatial.continuous_reverseField.measurable,rfl⟩
  filter_upwards [hm.quasiMeasurePreserving.ae h] with F hF
  exact Profiles.localize unitTime hF hr sublinear_zero

theorem aemeasurable_joint (n : ℕ) (w α : ℝ) : AEMeasurable (joint n w α) process :=
  (Spatial.layer_law _ _ _).measurable.aemeasurable.prodMk
    (((measurable_profile _ _ _).comp (clocksAt_law _).measurable).aemeasurable.prodMk
      (PointSource.continuous_parabolic.measurable.comp_aemeasurable
        ((PointSource.aemeasurable_profile n w α).comp_quasiMeasurePreserving
          (clocksAt_law n).quasiMeasurePreserving)))

theorem joint_limit (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => Spatial.layerLaw (k j) (W (k j)) (A (k j))) atTop (𝓝 P))
    (hl : ∀ᵐ F ∂(P : Measure Passage), localized unitTime (0,F)) :
    TendstoInDistribution (fun j => joint (k j) (W (k j)) (A (k j))) atTop limit
      (fun _ => process) (P : Measure Passage) := by
  have h := (observed_limit hs hk hp hl).continuous_comp continuous_extend
  refine ⟨fun _ => aemeasurable_joint _ _ _,h.aemeasurable_limit,h.tendsto.congr' ?_⟩
  filter_upwards [hk.eventually_gt_atTop 0] with j hj
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr (joint_ae hj _ _).symm)

theorem profile_limit (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun j => Spatial.layerLaw (k j) (W (k j)) (A (k j))) atTop (𝓝 P))
    (hl : ∀ᵐ F ∂(P : Measure Passage), localized unitTime (0,F)) :
    Tendsto (fun j => profileLaw (k j) (W (k j)) (A (k j))) atTop
      (𝓝 (P.map (Transition.output unitTime 0))) := by
  have h := (observed_limit hs hk hp hl).continuous_comp continuous_snd
  refine h.tendsto.congr fun j => ProbabilityMeasure.toMeasure_injective ?_
  change process.map (profile (k j) (W (k j)) (A (k j)) ∘ clocksAt (k j)) =
    (clocks (k j)).map (profile (k j) (W (k j)) (A (k j)))
  rw [← Measure.map_map (measurable_profile _ _ _) (clocksAt_law _).measurable,
    (clocksAt_law _).map_eq]

end

end KPZ.FlatProfile
