module

public import KPZ.AiryOne.Convolution
public import KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace KPZ.AiryOne

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint MeasureTheory Set
noncomputable section

variable {c x M : ℝ}

theorem measurable_free (x u : ℝ) : Measurable (fun z => free x z u) :=
  measurable_mqrAiryKernel _ _ _

theorem integrable_weight : Integrable (fun z : ℝ => Real.exp (-|z|)) := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic
    exact fun z hz => by simp [abs_of_nonpos (mem_Iic.mp hz)]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi
    exact fun z hz => by simp [abs_of_pos (mem_Ioi.mp hz)]

private theorem integrable_positive (x y u v : ℝ) :
    IntegrableOn (fun z => free x (-z) u * free y z v) (Ici (0:ℝ)) := by
  let D := 1+|x|+|y|
  obtain ⟨C,hC,h⟩ := free_bound (x := x) (M := D+1)
    (by unfold D; linarith [neg_le_abs x,abs_nonneg y])
  obtain ⟨B,hB,h'⟩ := free_bound (x := y) (M := D)
    (by unfold D; linarith [neg_le_abs y,abs_nonneg x])
  have hm := ((measurable_free x u).comp measurable_neg).mul (measurable_free y v)
  refine ((integrable_weight.const_mul (C*B*Real.exp (-(D+1)*u-D*v))).integrableOn).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0:ℝ)))] with z hz
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mem_Ici.mp hz)]
  refine (mul_le_mul (h (-z) u) (h' z v) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,mul_assoc (C*B),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem integrable_cross (x y u v : ℝ) :
    Integrable (fun z => free x (-z) u * free y z v) := by
  rw [← integrableOn_univ,← Iic_union_Ici (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ (integrable_positive x y u v)
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun z : ℝ => -z := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp only [Function.comp_def,neg_preimage,neg_Iic,neg_zero,neg_neg]
  simpa only [mul_comm] using integrable_positive y x v u

def reflectedPart (x y u v z : ℝ) : ℝ :=
  free (-x) (-|z|) u * free y z v + free (-x) z u * free y (-|z|) v -
    free (-x) (-|z|) u * free y (-|z|) v

theorem integral_reflected (hc : 0 < c) (h : c^3 = 2) (x y u v : ℝ)
    (hi : Integrable (reflectedPart x y u v)) :
    (∫ z, reflectedPart x y u v z) = scaledCommon c x y u v := by
  let f (z : ℝ) := free (-x) (-z) u * free y z v
  have hf : Integrable f := integrable_cross _ _ _ _
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hd (g : ℝ → ℝ) (hg : Integrable g) :
      (∫ z, g z + g (-z)) = 2 * ∫ z, g z := by
    have hn : Integrable (fun z => g (-z)) := hm.integrable_comp_of_integrable hg
    rw [integral_add hg hn,two_mul]
    exact congrArg (_ + ·) (hm.integral_comp (Homeomorph.neg ℝ).measurableEmbedding g)
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [← free_convolution hc h,← hd _ hi,← hd f hf]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [reflectedPart,abs_neg,neg_neg,f]
  rcases le_total z 0 with hz|hz
  · rw [abs_of_nonpos hz,neg_neg]
    ring
  rw [abs_of_nonneg hz]
  ring

end
end KPZ.AiryOne
