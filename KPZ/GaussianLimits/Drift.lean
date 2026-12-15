module

public import KPZ.GaussianLimits.Rational

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}
open KPZ.Drift

private theorem field_moment (hl : Converges ρ κ A W σ ν) (q : R4up) :
    MemLp (fun F => F q) 4 (ν : Measure Intrinsic.Passage) := by
  have hm : Measurable (fun F : Intrinsic.Passage => F q) := (continuous_eval_const _).measurable
  rw [memLp_iff,eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr
    (hl.field.moments {q} isCompact_singleton 4 (by norm_num)))
  apply lintegral_mono
  intro F
  refine le_trans ?_ (le_iSup (fun x : ({q} : Set R4up) => ENNReal.ofReal (|F x|^(4:ℝ)))
    ⟨q,Set.mem_singleton _⟩)
  simp only [Real.eNorm_eq_ofReal_abs,ENNReal.toReal_ofNat]
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]

private theorem at_zero (h : Brownian.Law σ D) (hl : Converges ρ κ A W σ ν) :
    MemLp (fun x => total x 0) 4 (limit σ ν : Measure Values) := by
  have hm : Measurable (fun x => total x 0) := (measurable_pi_apply 0).comp measurable_total
  rw [← (read_law σ ν).map_eq,memLp_map_measure_iff hm.aestronglyMeasurable measurable_read.aemeasurable,
    ProbabilityMeasure.toMeasure_prod]
  have h₁ : MemLp (fun F => readField F 0) 4 (ν : Measure Intrinsic.Passage) :=
    field_moment hl _
  have h₂ : MemLp (fun f => readLine f 0) 4 (σ : Measure Line) :=
    (h.gaussian.hasGaussianLaw_eval _).memLp (by norm_num)
  exact (h₁.comp_measurePreserving measurePreserving_snd).add
    (h₂.comp_measurePreserving measurePreserving_fst)

private theorem bounded_measurable (p : ℝ) :
    MeasurableSet {x : Values | BddAbove (Set.range fun z => total x z + Response.drift p z)} := by
  have he : {x : Values | BddAbove (Set.range fun z => total x z + Response.drift p z)} =
      ⋃ n : ℕ, ⋂ z : ℚ, {x : Values | total x z + Response.drift p z ≤ n} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨n,hn⟩ := exists_nat_ge b
      exact ⟨n,fun z => (hb ⟨z,rfl⟩).trans hn⟩
    · rintro ⟨n,hn⟩
      refine ⟨n,?_⟩
      rintro _ ⟨z,rfl⟩
      exact hn z
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun z =>
    measurableSet_le (((measurable_pi_apply z).comp measurable_total).add measurable_const)
      measurable_const

theorem drift (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hD : 0 < D) :
    Response.DriftLaw (limit σ ν : Measure Values) total := by
  refine Response.DriftLaw.of_currents measurable_total (at_zero h hl) (fun p _ => ?_) (fun p _ => ?_)
  · have hm : Measurable (fun ω => Response.currentAt (total ω) (Response.drift p)) :=
      (Response.measurable_currentAt (Response.drift p)).comp measurable_total
    rw [← (read_law σ ν).map_eq,memLp_map_measure_iff hm.aestronglyMeasurable
      measurable_read.aemeasurable,ae_map_iff measurable_read.aemeasurable (bounded_measurable p)]
    have hp := linearDrift_lipschitz (p := p) (A := ‖p‖₊) (by simp)
    refine ⟨?_,(Drift.optimized hρ hl).mono fun w hw =>
      (current_eq (hw unitTime (linearDrift p) hp)).1⟩
    obtain ⟨_,_,hn⟩ := norms hρ hl ‖p‖₊ 1 (q := 4) (by norm_num) (by norm_num)
    have hf := (hn unitTime (by simp [unitTime]) 0).choose_spec.2.2.2.2 (linearDrift p) hp
    exact (memLp_congr_ae (gain_eq hρ hl p)).mpr hf.finite
  · have hm : Measurable (fun ω => Response.currentAt (total ω) (Response.drift p)) :=
      (Response.measurable_currentAt (Response.drift p)).comp measurable_total
    rw [← (read_law σ ν).map_eq,integral_map measurable_read.aemeasurable
      hm.aestronglyMeasurable,integral_congr_ae (gain_eq hρ hl p)]
    simpa [unitTime] using (TiltLaw.quadratic hρ hl h hD).1 unitTime p

end
end KPZ.GaussianLimits
