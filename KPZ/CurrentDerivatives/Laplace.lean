module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory Filter Topology Real
open scoped ContDiff
noncomputable section

abbrev Slopes := ℝ × ℝ
abbrev Functional := Slopes →L[ℝ] ℝ

namespace Laplace

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Ω → Functional} {F : Ω → V}

def transform (μ : Measure Ω) (H : Ω → Functional) (F : Ω → V) (x : Slopes) :=
  ∫ w, exp (H w x) • F w ∂μ

def raise (H : Ω → Functional) (F : Ω → V) (w : Ω) := (H w).smulRight (F w)

structure Data (μ : Measure Ω) (H : Ω → Functional) (F : Ω → V) : Prop where
  functional : AEStronglyMeasurable H μ
  weight : AEStronglyMeasurable F μ
  envelope : ∀ t : ℝ, 0 ≤ t → Integrable (fun w => exp (t*‖H w‖)*‖F w‖) μ

theorem Data.next (h : Data μ H F) : Data μ H (raise H F) := by
  have hc : Continuous (fun q : Functional × V =>
      ContinuousLinearMap.smulRightL ℝ Slopes V q.1 q.2) := by fun_prop
  have hm : AEStronglyMeasurable (raise H F) μ :=
    hc.comp_aestronglyMeasurable (h.functional.prodMk h.weight)
  refine ⟨h.functional,hm,fun t ht => ?_⟩
  apply (h.envelope (t+1) (by positivity)).mono'
    ((Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul h.functional.norm)).mul hm.norm)
  filter_upwards with w
  change ‖exp (t*‖H w‖) * ‖raise H F w‖‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity),raise,ContinuousLinearMap.norm_smulRight_apply,
    ← mul_assoc,add_mul,one_mul,exp_add]
  gcongr
  linarith [Real.add_one_le_exp ‖H w‖]

omit [MeasurableSpace Ω] in
private theorem bound (x : Slopes) (t : ℝ) (hx : ‖x‖ ≤ t) (w : Ω) :
    ‖exp (H w x) • F w‖ ≤ exp (t*‖H w‖)*‖F w‖ := by
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply exp_monotone
  rw [mul_comm]
  exact (le_abs_self _).trans (((H w).le_opNorm x).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))

theorem Data.integrable (h : Data μ H F) (x : Slopes) :
    Integrable (fun w => exp (H w x) • F w) μ := by
  have hc : Continuous (fun H : Functional => exp (H x)) := by fun_prop
  exact (h.envelope ‖x‖ (norm_nonneg _)).mono'
    ((hc.comp_aestronglyMeasurable h.functional).smul h.weight)
    (ae_of_all _ (bound x _ le_rfl))

theorem Data.derivative (h : Data μ H F) (x : Slopes) :
    HasFDerivAt (transform μ H F) (transform μ H (raise H F) x) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z w => exp (H w z) • F w) (F' := fun z w => exp (H w z) • raise H F w)
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun z => (h.integrable z).1)
    (h.integrable x) (h.next.integrable x).1 ?_ (h.next.envelope (1+‖x‖) (by positivity))
  · filter_upwards with w z _
    convert (H w).hasFDerivAt.exp.smul_const (F w) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [raise,smul_smul]
  filter_upwards with w z hz
  exact bound (H := H) (F := raise H F) z _ ((norm_le_norm_sub_add z x).trans
    (add_le_add_left (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le) _)) w

theorem Data.fderiv (h : Data μ H F) :
    fderiv ℝ (transform μ H F) = transform μ H (raise H F) :=
  funext fun _ => (h.derivative _).fderiv

theorem Data.smooth (h : Data μ H F) : ContDiff ℝ ∞ (transform μ H F) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing V with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (transform μ H F) from fun x =>
      (h.derivative x).differentiableAt).continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,h.fderiv]
    exact ⟨fun x => (h.derivative x).differentiableAt,by simp,ih h.next⟩

theorem Data.estimate (h : Data μ H F) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (transform μ H F) 0‖ ≤ ∫ w, ‖H w‖^k * ‖F w‖ ∂μ := by
  induction k generalizing V with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    simpa [transform] using norm_integral_le_integral_norm F (μ := μ)
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv,h.fderiv]
    simpa only [raise,ContinuousLinearMap.norm_smulRight_apply,pow_succ,mul_assoc] using ih h.next

end Laplace
end
end KPZ.CurrentDerivatives
