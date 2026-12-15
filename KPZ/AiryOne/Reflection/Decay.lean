/-
Adapted from Scott Armstrong, KPZ-directed-landscape, Apache-2.0.
https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Airy/MqrFree/PositiveTimeScale.lean
The ray dilation retains the quadratic term for arbitrary spatial argument.
-/
module

public import KPZDirectedLandscape.KPZFixedPoint.Scatter.AiryContours
import all KPZDirectedLandscape.Airy.MqrFree.PositiveTimeScale
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

variable {M : ℝ}

private theorem scale (hM : 0 < M) (x b t z v : ℝ) :
    airyKernel ⟨1,zero_lt_one⟩ (x-t) z v =
      M * airyKernel ⟨M^3,pow_pos hM 3⟩ (M^2*x - M^2*t) (M*(z-v+b)) (M*b) := by
  let r : TASEP.Positive := ⟨M^3,pow_pos hM 3⟩
  have hs (u : ℝ) : airyIntegrand r (M^2*x - M^2*t) (M*(z-v+b)) (M*b) u =
      airyIntegrand ⟨1,zero_lt_one⟩ (x-t) z v (M*u) := by
    rw [airyIntegrand,airyIntegrand,Airy.freeRay_scale hM,Airy.freeRay_tangent_scale hM]
    congr 3
    dsimp [r]
    push_cast
    ring
  unfold airyKernel
  unfold r at hs
  simp_rw [hs]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hM),Complex.smul_re,smul_eq_mul,
    mul_inv_cancel_left₀ hM.ne']

private theorem shift (r : TASEP.Positive) (x v t : ℝ) {z : ℝ} (hz : z ≤ 0) :
    |airyKernel r (x-t) z v| ≤ (∫ a, ‖scatterAiryFactor r x 0 v a‖) * exp (z-t) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← integral_scatterAiryFactor_eq_kernel,
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((integrable_scatterAiryFactor r x 0 v).norm.mul_const _)
  refine ae_of_all _ fun a => ?_
  rw [← scatterAiryFactor_mul_weight,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Complex.norm_exp,exp_le_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.mul_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.ofReal_re,scatterContour_sq_re,mul_one]
  exact sub_le_sub_right (by simpa using
    mul_le_mul_of_nonpos_right (scatterContour_re_ge_one a) hz) _

theorem time_decay (x b : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t z v : ℝ, b ≤ v-z →
      |airyKernel ⟨1,zero_lt_one⟩ (x-t) z v| ≤ C * exp (-M*(v-z)) * exp (-t*M^2) := by
  let r : TASEP.Positive := ⟨M^3,pow_pos hM 3⟩
  let I := ∫ a, ‖scatterAiryFactor r (M^2*x) 0 (M*b) a‖
  have hi : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨M * (I+1) * exp (M*b),by positivity,?_⟩
  intro t z v h
  have hz : M*(z-v+b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith)
  rw [scale hM x b,abs_mul,abs_of_pos hM]
  calc
    _ ≤ M * (I * exp (M*(z-v+b) - M^2*t)) :=
      mul_le_mul_of_nonneg_left (shift r _ _ _ hz) hM.le
    _ ≤ M * ((I+1) * exp (M*(z-v+b) - M^2*t)) := by gcongr; simp
    _ = _ := by
      rw [← mul_assoc,mul_assoc _ (exp (M*b)),← exp_add,mul_assoc _ (exp _),← exp_add]
      congr 2
      ring

end
end KPZ.AiryOne.Reflection
