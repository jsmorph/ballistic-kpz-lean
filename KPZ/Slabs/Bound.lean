module

public import KPZ.Slabs.Interval

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Comparison.Endpoint

variable (f : BoundedContinuousFunction ℝ ℝ)

def supTest : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  .mkOfBound ⟨upper f,continuous_upper f⟩ (‖f‖+‖f‖) (fun _ _ =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (upper_norm f _) (upper_norm f _)))

theorem integral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {Y : Ω → ℝ × ℝ} {c : ℝ} (hx : Measurable X) (hy : Measurable Y)
    (h : Except μ c (fun ω => X ω ∈ Icc (Y ω).1 (Y ω).2)) :
    (∫ ω, f (X ω) ∂μ) ≤ (∫ ω, supTest f (Y ω) ∂μ) + 2*‖f‖*c := by
  let E := {ω | ¬ X ω ∈ Icc (Y ω).1 (Y ω).2}
  have hE : MeasurableSet E :=
    ((measurableSet_le hy.fst hx).inter (measurableSet_le hx hy.snd)).compl
  have hf : Integrable (fun ω => f (X ω)) μ := Integrable.of_bound (f.continuous.measurable.comp hx).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hg : Integrable (fun ω => supTest f (Y ω)) μ := Integrable.of_bound ((supTest f).continuous.measurable.comp hy).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun _ => upper_norm f _)
  let Z := E.indicator (fun _ => 2*‖f‖)
  have hi : Integrable Z μ := (integrable_const _).indicator hE
  have hz : (∫ ω, Z ω ∂μ) ≤ 2*‖f‖*c := by
    unfold Z
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine le_trans ?_ (add_le_add le_rfl hz)
  rw [← integral_add hg hi]
  apply integral_mono hf (hg.add hi)
  intro ω
  change f (X ω) ≤ upper f (Y ω) + Z ω
  by_cases hω : ω ∈ E
  · simp only [Z,Set.indicator_of_mem hω]
    have hu := (le_abs_self _).trans (f.norm_coe_le_norm (X ω))
    have hl := neg_le_of_abs_le (upper_norm f (Y ω))
    linarith
  have he : X ω ∈ Icc (Y ω).1 (Y ω).2 := by_contra hω
  rw [show Z ω = 0 from Set.indicator_of_notMem hω _,add_zero]
  exact upper_bounds f he.1 he.2

end
end KPZ.Slabs
