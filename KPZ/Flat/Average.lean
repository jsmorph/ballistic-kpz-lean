module

public import KPZ.Flat.Telescope

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {m : ℕ} {l : ℝ} {β z : Fin m → ℝ}
  {ρ : ProbabilityMeasure ℝ} {s t : Time}

def unit : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1),⟨by simp [Real.volume_Icc]⟩⟩

def narrow (n : ℕ) := unit.map (fun x => scale n * x)

theorem narrow_averaging (n : ℕ) : Jump.Averaging (narrow n) := by
  have hp := scale_pos n
  have hm : Measurable (fun x => scale n*x) := by fun_prop
  refine ⟨max (scale n) (scale n)⁻¹,lt_of_lt_of_le hp (le_max_left _ _),?_,?_⟩
  · rw [narrow,ProbabilityMeasure.toMeasure_map,ae_map_iff hm.aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc
      (s := Icc 0 1)] with x hx
    rw [abs_of_nonneg (mul_nonneg hp.le hx.1)]
    exact (mul_le_of_le_one_right hp.le hx.2).trans (le_max_left _ _)
  · intro x y hxy
    rw [narrow,ProbabilityMeasure.toMeasure_map,Measure.real_def,
      Measure.map_apply hm measurableSet_Icc,preimage_const_mul_Icc₀ _ _ hp]
    change (volume.restrict (Icc (0:ℝ) 1)).real (Icc _ _) ≤ _
    rw [measureReal_restrict_apply measurableSet_Icc]
    apply le_trans (measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne)
    rw [Real.volume_real_Icc,← sub_div,max_eq_left (div_nonneg (sub_nonneg.mpr hxy) hp.le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hxy)

def correlation (σ : LineLaw) (P Q : FieldLaw) (l : ℝ) (β z : Fin m → ℝ)
    (s t : Time) (W : ℝ) :=
  ∫ w, value l β z W (bridge s t w) ∂((σ.prod Q).prod P : Measure Double)

theorem correlation_bound (σ : LineLaw) (P Q : FieldLaw) (l : ℝ) (β z : Fin m → ℝ)
    (s t : Time) (W : ℝ) : ‖correlation σ P Q l β z s t W‖ ≤ 1 := by
  unfold correlation
  simpa using norm_integral_le_of_norm_le_const (C := 1)
    (μ := ((σ.prod Q).prod P : Measure Double))
    (f := fun w => value l β z W (bridge s t w))
    (ae_of_all _ fun w => (Jump.norm_character _ _ _ _).le)

@[fun_prop] theorem continuous_correlation (σ : LineLaw) (P Q : FieldLaw)
    (l : ℝ) (β z : Fin m → ℝ) (s t : Time) :
    Continuous (correlation σ P Q l β z s t) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro x
    exact ((continuous_value _ _ _ _).measurable.comp (measurable_bridge _ _)).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun _ => (Jump.norm_character _ _ _ _).le
  · exact integrable_const _
  apply ae_of_all
  intro w
  unfold value Jump.character
  fun_prop

theorem narrow_limit (σ : LineLaw) (P Q : FieldLaw) (l : ℝ) (β z : Fin m → ℝ)
    (s t : Time) :
    Tendsto (fun n => average σ P Q (narrow n) l β z s t) atTop
      (𝓝 (correlation σ P Q l β z s t 0)) := by
  let g := correlation σ P Q l β z s t
  have hg : Continuous g := continuous_correlation _ _ _ _ _ _ _ _
  have he (n : ℕ) : average σ P Q (narrow n) l β z s t =
      ∫ x, g (scale n*x) ∂(unit : Measure ℝ) := by
    change (∫ W, g W ∂(narrow n : Measure ℝ)) = _
    rw [narrow,ProbabilityMeasure.toMeasure_map,integral_map (by fun_prop)
      hg.measurable.aestronglyMeasurable]
  simp_rw [he]
  have ht := tendsto_integral_of_dominated_convergence (μ := (unit : Measure ℝ))
    (F := fun n x => g (scale n*x)) (f := fun _ => g 0) (fun _ => 1)
    (by fun_prop) (integrable_const _)
    (fun n => ae_of_all _ fun x => correlation_bound _ _ _ _ _ _ _ _ _)
    (ae_of_all _ fun x => (hg.tendsto 0).comp (by simpa using scale_limit.mul_const x))
  simpa using ht

theorem swap (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.Averaged σ P Q)
    (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) (hab : s.val < t.val) :
    correlation σ P Q l β z s t 0 = correlation σ P Q l β z t s 0 :=
  tendsto_nhds_unique_of_eventuallyEq (narrow_limit _ _ _ _ _ _ _ _)
    (narrow_limit _ _ _ _ _ _ _ _) (Eventually.of_forall fun n =>
      (small_step hP hQ hs ha he (narrow_averaging n) h z).swap hab)

end
end KPZ.Flat
