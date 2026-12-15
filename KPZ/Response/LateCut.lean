module

public import KPZ.Response.LateSupport
public import KPZ.Response.AnnulusTheorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus Marks Experiment
open scoped ENNReal

variable {n N : ℝ≥0} {R : ℕ} {L D g a : ℝ} {e : Experiment} {F : Set Input}

theorem cut_bound (hn : 8 ≤ (n:ℝ)) (he : e.Admissible R g)
    (he' : e.Admissible ⌊(n:ℝ)^2⌋₊ g) (hg : 0 < g)
    (hD : 0 ≤ D) (hl : 4+3*D ≤ L)
    (hF : MeasurableSet F) (hq : ∀ y ∉ F, Quiet n N R L y)
    (ha : a ∈ Set.Ioc ((N:ℝ)/2) N) :
    cutMass N a (e.clipped n L) ≤
      (∫⁻ y in F, ∑' x, Annulus.weight e N x y a ∂law) +
      ENNReal.ofReal (6*L^2*(cutsLaw N a).real (Truncation.exception n 0 D)) := by
  have hL : 1 ≤ L := by linarith
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have h := split_law N (a := a) ⟨lt_of_le_of_lt (by positivity) ha.1,ha.2⟩
  have hp := h.quasiMeasurePreserving.ae (marked_at N a)
  have hm := (Truncation.exception_measurable n 0 D).preimage h.measurable
  rw [cutMass,← h.lintegral_comp (Measurable.tsum fun z =>
    (e.clipped_measurable n L z).ennreal_ofReal),← lintegral_add_compl _ hF]
  refine add_le_add (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae hp] with y hy
    exact tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (e.clipped_le n h₀ hy x)
  rw [← h.measureReal_preimage (Truncation.exception_measurable n 0 D).nullMeasurableSet,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 6*L^2),ofReal_measureReal,← setLIntegral_const,
    ← lintegral_indicator hm]
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral Fᶜ _)
  filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem hF.compl,ae_restrict_of_ae
    (sampled (dates_countable n N a))] with y hy hy' hs
  by_cases hb : split N a y ∈ Truncation.exception n 0 D
  · rw [Set.indicator_of_mem (show y ∈ split N a ⁻¹' Truncation.exception n 0 D from hb)]
    exact clipped_sum (he.separated hg) hL hy n
  have hz (x : ℤ) : ENNReal.ofReal (e.clipped n L x (split N a y)) = 0 := by
    apply ENNReal.ofReal_eq_zero.mpr
    apply (e.clipped_le n h₀ hy x).trans
    exact not_lt.mp fun hx => hq y hy' a ha hs he x
      (Experiment.has_near hn he' hy hD hl hb hx).2
  simp only [hz,tsum_zero,zero_le]

theorem total_bound {δ p B : ℝ} (hn : 8 ≤ (n:ℝ)) (he : e.Admissible R g)
    (he' : e.Admissible ⌊(n:ℝ)^2⌋₊ g) (hg : 0 < g)
    (hD : 0 ≤ D) (hl : 4+3*D ≤ L)
    (hq : Comparison.Endpoint.Except law p (Quiet n N R L))
    (hδ : ∀ a ∈ Set.Ioc ((N:ℝ)/2) N, (cutsLaw N a).real (Truncation.exception n 0 D) ≤ δ)
    (hB : (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal B ^ 2) :
    timeMass N (Set.Ioc ((N:ℝ)/2) N) e.combined ≤
      ENNReal.ofReal B * (ENNReal.ofReal p)^(1/2:ℝ) + ENNReal.ofReal (6*L^2*δ*N) +
        weightMass N (e.discarded n L) := by
  let U := {y | ¬Quiet n N R L y}
  let F := toMeasurable law U
  have hF : MeasurableSet F := measurableSet_toMeasurable _ _
  have h₁ : law F ≤ ENNReal.ofReal p := by
    rw [measure_toMeasurable]
    exact (ofReal_measureReal (μ := law) (s := U)).symm.le.trans (ENNReal.ofReal_le_ofReal hq)
  have h₂ : ∀ y ∉ F, Quiet n N R L y := fun _ hy =>
    of_not_not (fun h => hy (subset_toMeasurable law U h))
  have h₃ := (weighted_event hB F).trans (mul_le_mul_right
    (ENNReal.rpow_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/2)) _)
  unfold totalWeight accumulated at h₃
  rw [lintegral_lintegral_swap
    (Measurable.tsum (Annulus.weight_measurable e N)).aemeasurable] at h₃
  have hI : Set.Ioc ((N:ℝ)/2) N ⊆ Set.Ioc (0:ℝ) N :=
    Set.Ioc_subset_Ioc_left (by positivity)
  refine (timeMass_combined e hI n L).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (add_le_add h₃ le_rfl)
  rw [ENNReal.ofReal_mul' N.coe_nonneg,show ENNReal.ofReal (N:ℝ) = volume (Set.Ioc (0:ℝ) N) by simp,
    ← setLIntegral_const,← lintegral_add_right _ measurable_const]
  refine le_trans ?_ (lintegral_mono_set hI)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact (cut_bound hn he he' hg hD hl hF h₂ ha).trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hδ _ ha) (by positivity))))

end Late

end Response

end
end KPZ
