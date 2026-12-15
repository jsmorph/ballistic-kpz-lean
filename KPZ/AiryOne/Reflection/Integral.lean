module

public import KPZ.AiryOne.Reflection.Transform
public import KPZDirectedLandscape.KPZFixedPoint.Scatter.AiryContours
import all KPZDirectedLandscape.KPZFixedPoint.Scatter.KernelIdentity

public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

variable (n : ℕ) (left : Bool) (x v : ℝ) {z : ℝ}

private theorem factor (r : TASEP.Positive) (x v z a : ℝ) :
    scatterAiryFactor r x 0 v a *
      Complex.exp ((scatterContour a : ℂ) * z) =
      scatterAiryFactor r x z v a := by
  simpa using scatterAiryFactor_mul_weight r x z v 0 a

theorem hit_nonpos (hz : z ≤ 0) :
    hittingAiryKernel (flat n) left ⟨1,zero_lt_one⟩ x z v =
      airyKernel ⟨1,zero_lt_one⟩ x z v := by
  apply Complex.ofReal_injective
  rw [← integral_scatterHitFactor_eq_kernel,← integral_scatterAiryFactor_eq_kernel]
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  change scatterAiryFactor ⟨1,zero_lt_one⟩ x 0 v a *
    transform n left (scatterContour a) z = _
  rw [nonpos n left _ hz,factor]

theorem hit_limit (hz : 0 ≤ z) :
    Tendsto (fun n => hittingAiryKernel (flat n) left ⟨1,zero_lt_one⟩ x z v)
      atTop (𝓝 (airyKernel ⟨1,zero_lt_one⟩ x (-z) v)) := by
  let r : TASEP.Positive := ⟨1,zero_lt_one⟩
  have h (a : ℝ) := zero_le_one.trans (scatterContour_re_ge_one a)
  have ht : Tendsto (fun n => ∫ a, scatterHitFactor (flat n) left r x z v a)
      atTop (𝓝 (∫ a, scatterAiryFactor r x (-z) v a)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun a => ‖scatterAiryFactor r x 0 v a‖)
      (fun n => (integrable_scatterHitFactor (flat n) left r x z v).aestronglyMeasurable)
      (integrable_scatterAiryFactor _ _ _ _).norm (fun n => ae_of_all _ fun a => ?_)
      (ae_of_all _ fun a => ?_)
    · unfold scatterHitFactor
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      simpa [transform] using bound n left (z:=z) (h a) le_rfl (by rw [scatterContour_sq_re]; norm_num)
    · have hlim := limit left hz (h a) (by rw [scatterContour_sq_re]; norm_num)
      have he : scatterAiryFactor r x (-z) v a = scatterAiryFactor r x 0 v a *
          Complex.exp (-(scatterContour a : ℂ) * z) := by
        simpa [mul_neg,neg_mul] using (factor r x v (-z) a).symm
      rw [he]
      change Tendsto (fun n => scatterAiryFactor r x 0 v a *
        transform n left (scatterContour a) z) atTop _
      exact hlim.const_mul _
  simp_rw [integral_scatterHitFactor_eq_kernel,integral_scatterAiryFactor_eq_kernel] at ht
  have hh := (Complex.continuous_re.tendsto _).comp ht
  simpa only [Function.comp_def,Complex.ofReal_re] using hh

end
end KPZ.AiryOne.Reflection
