module

public import KPZ.Response.TiltError

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {V : ℝ≥0}

private theorem integral_prod_gaussian (ν : Measure E) (hV : 0 < V)
    (a : ℝ) (F : E × ℝ → ℝ) :
    (∫ p, F p ∂ν.prod (gaussianReal a V)) =
      ∫ p, gaussianPDFReal a V p.2 * F p ∂ν.prod volume := by
  rw [gaussianReal_of_var_ne_zero a hV.ne',prod_withDensity_right (measurable_gaussianPDF _ _),
    integral_withDensity_eq_integral_toReal_smul (f := fun p : E × ℝ => gaussianPDF a V p.2)
      ((measurable_gaussianPDF _ _).comp measurable_snd)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF,smul_eq_mul]

private theorem tilted_density (hV : 0 < V) (s x : ℝ) :
    gaussianPDFReal 0 V x * exp (s*x) =
      exp ((V:ℝ) * s^2 / 2) * gaussianPDFReal ((V:ℝ)*s) V x := by
  have hv := NNReal.coe_pos.mpr hV
  rw [gaussianPDFReal,gaussianPDFReal,sub_zero]
  rw [mul_assoc,← exp_add,mul_left_comm,← exp_add]
  congr 2
  field_simp
  ring

/-- Shift one Gaussian coordinate while retaining the independent variables. -/
theorem tiltedMean_shift {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → E} {Z : Ω → ℝ} {F : E × ℝ → ℝ}
    (hV : 0 < V) (hW : Measurable W) (hZ : MeasurePreserving Z μ (gaussianReal 0 V))
    (hi : IndepFun W Z μ) (hF : Measurable F) (s : ℝ) :
    tiltedMean μ (fun x => F (W x,Z x)) Z s =
      exp ((V:ℝ)*s^2/2) * ∫ x, F (W x,Z x+(V:ℝ)*s) ∂μ := by
  let ν := μ.map W
  have hj : MeasurePreserving (fun x => (W x,Z x)) μ (ν.prod (gaussianReal 0 V)) := by
    refine ⟨hW.prodMk hZ.measurable,?_⟩
    rw [hi.map_prod_eq_prod_map_map hW.aemeasurable hZ.measurable.aemeasurable,hZ.map_eq]
  have ht : MeasurePreserving (fun z : ℝ => z+(V:ℝ)*s) (gaussianReal 0 V)
      (gaussianReal ((V:ℝ)*s) V) :=
    ⟨by fun_prop,by rw [gaussianReal_map_add_const,zero_add]⟩
  have h := ((MeasurePreserving.id ν).prod ht).comp hj
  have he : tiltedMean μ (fun x => F (W x,Z x)) Z s =
      ∫ p, F p * exp (s*p.2) ∂ν.prod (gaussianReal 0 V) :=
    hj.hasLaw.integral_comp (f := fun p => F p * exp (s*p.2)) (by fun_prop)
  have he' : (∫ x, F (W x,Z x+(V:ℝ)*s) ∂μ) =
      ∫ p, F p ∂ν.prod (gaussianReal ((V:ℝ)*s) V) :=
    h.hasLaw.integral_comp hF.aestronglyMeasurable
  rw [he,he',integral_prod_gaussian ν hV,integral_prod_gaussian ν hV,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_comm (F p),← mul_assoc,tilted_density hV,mul_assoc]

end Response

end
end KPZ
