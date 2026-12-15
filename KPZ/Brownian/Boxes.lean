module

public import KPZ.Mixing.MeanTest

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open MeasurableSpace

variable {ι Ω : Type} [Finite ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ι → ℝ} {Y : Ω → ℝ}

private theorem boxes_ext {ν ξ : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (h : ∀ v, ν (Set.Iic v) = ξ (Set.Iic v)) : ν = ξ := by
  let C : ι → Set (Set ℝ) := fun _ => Set.range Set.Iic
  have hc (i) : IsCountablySpanning (C i) := by
    refine ⟨fun n => Set.Iic n, fun n => ⟨n,rfl⟩, Set.eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  obtain ⟨B,hB,hB'⟩ := IsCountablySpanning.pi hc
  refine Measure.ext_of_generateFrom_of_iUnion _ B
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Iic ℝ).symm) hc).symm
    (IsPiSystem.pi fun _ => isPiSystem_Iic) hB' hB (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨s,hs,rfl⟩
  choose v hv using fun i => (show ∃ t : ℝ, Set.Iic t = s i from hs i trivial)
  rw [← funext hv, Set.pi_univ_Iic]
  exact h v

private theorem weighted_map (hm : Measurable U) (hy : Integrable Y μ)
    (h : ∀ v, ∫ x in U ⁻¹' Set.Iic v, Y x ∂μ = 0) :
    (μ.withDensity (fun x => ENNReal.ofReal (Y x))).map U =
      (μ.withDensity (fun x => ENNReal.ofReal (-Y x))).map U := by
  have : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (Y x))) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact hy.lintegral_lt_top⟩
  apply boxes_ext
  intro v
  have hs : MeasurableSet (Set.Iic v) := measurableSet_Iic
  rw [Measure.map_apply hm hs, Measure.map_apply hm hs, withDensity_apply _ (hm hs),
    withDensity_apply _ (hm hs)]
  have hi : Integrable Y (μ.restrict (U ⁻¹' Set.Iic v)) := hy.integrableOn
  apply (ENNReal.toReal_eq_toReal_iff' hi.lintegral_lt_top.ne hi.neg.lintegral_lt_top.ne).mp
  exact sub_eq_zero.mp ((integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi).symm.trans (h v))

theorem boxes_test (hm : Measurable U) (hY : Measurable Y) (hy : Integrable Y μ)
    (h : ∀ v, ∫ x in U ⁻¹' Set.Iic v, Y x ∂μ = 0)
    {g : (ι → ℝ) → ℂ} (hg : Measurable g) {C : ℝ} (hb : ∀ v, ‖g v‖ ≤ C) :
    (∫ x, g (U x) * (Y x : ℂ) ∂μ) = 0 := by
  have hd := congrArg (fun ν : Measure (ι → ℝ) => ∫ y, g y ∂ν) (weighted_map hm hy h)
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hY.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (show Measurable fun x => -Y x from hY.neg).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hd
  simp only [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm _ (g _)] at hd
  have hm' : AEStronglyMeasurable (fun x => g (U x)) μ := (hg.comp hm).aestronglyMeasurable
  have hb' := ae_of_all μ fun x => hb (U x)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    ((integral_sub (hy.pos_part.ofReal.bdd_mul hm' hb')
      (hy.neg_part.ofReal.bdd_mul hm' hb')).trans (sub_eq_zero.mpr hd))
  rw [← mul_sub]
  apply congrArg (fun z : ℂ => g (U x) * z)
  have hzero : max (Y x) 0 - max (-Y x) 0 = Y x := by grind
  exact (congrArg Complex.ofReal hzero.symm).trans (Complex.ofReal_sub _ _)

end
end KPZ.Brownian
