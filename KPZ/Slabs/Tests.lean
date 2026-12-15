module

public import KPZ.Slabs.Pinch
public import KPZ.Slabs.Bound

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {t u : Time} {F : Passage} {η : ℝ} {ν : FieldLaw} {n k : ℕ}
  {r : ℕ → ℝ≥0} {T : ℝ≥0}

variable (f : BoundedContinuousFunction ℝ ℝ)

theorem supTest_diag (x : ℝ) : supTest f (x,x) = f x := upper_diag _ _

theorem measurable_interval (m : ℕ) (t : Time) (x : ℝ≥0) :
    Measurable (fun ρ => interval m (params t x,base x ρ)) :=
  (interval m).continuous.measurable.comp (measurable_const.prodMk (measurable_field _ _ _))

theorem map_integral (m : ℕ) (p : Time × Time × ℝ × ℝ) (ν : FieldLaw) :
    (∫ y, supTest f y ∂(ν.map (fun F => interval m (p,F)) : Measure (ℝ × ℝ))) =
      ∫ F, supTest f (interval m (p,F)) ∂(ν : Measure Passage) := by
  rw [ProbabilityMeasure.toMeasure_map,integral_map _ (supTest f).continuous.aestronglyMeasurable]
  exact ((interval m).continuous.comp (continuous_const.prodMk continuous_id)).aemeasurable

theorem window_limit (t : Time) (m : ℕ) (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun j => fieldLaw (index (r j))) atTop (𝓝 ν)) :
    Tendsto (fun j => ∫ ρ, supTest f (interval m (params t (r j),base (r j) ρ)) ∂process) atTop
      (𝓝 (∫ F, f (window m t F) ∂(ν : Measure Passage))) := by
  have hm := Laws.vary hf (interval m) ((params_limit t).comp hr)
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm (supTest f)
  have hd (F : Passage) : supTest f (interval m ((t,t,1,0),F)) = f (window m t F) := by
    simp [interval,supTest_diag]
  simp only [map_integral,Function.comp_apply,hd] at he
  refine he.congr fun j => ?_
  unfold fieldLaw
  rw [law_eq,integral_map (measurable_field _ _ _).aemeasurable]
  · rfl
  exact ((supTest f).continuous.measurable.comp
    ((interval m).continuous.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable

theorem maximum_limit (t : Time) (he : 0 < η)
    (hh : ∀ᵐ F ∂(ν : Measure Passage), Free.Coercive η F) :
    Tendsto (fun m => ∫ F, f (window m t F) ∂(ν : Measure Passage)) atTop
      (𝓝 (∫ F, f (maximum t F) ∂(ν : Measure Passage))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun m => (f.continuous.comp ((continuous_window m).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _) ?_
  filter_upwards [hh] with F h
  exact tendsto_const_nhds.congr' ((windows h he t).mono fun _ h => congrArg f h.symm)

end
end KPZ.Slabs
