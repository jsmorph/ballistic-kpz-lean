module

public import KPZ.Reference.Scale
public import KPZ.Brownian.Basic

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Set

theorem exp_transform {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z.re < r) :
    (∫ t, Complex.exp (z * t) ∂expMeasure r) = r/((r:ℂ)-z) := by
  have h : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hm : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have hf : ∀ᵐ t ∂(volume : Measure ℝ), exponentialPDF r t < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun t : ℝ => (exponentialPDF r t).toReal • Complex.exp (z*t)) =
      (Ici (0:ℝ)).indicator (fun t : ℝ => (r:ℂ)*Complex.exp ((z-r)*t)) := by
    funext t
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem ht]
      simp [exponentialPDF,exponentialPDFReal,gammaPDFReal,ht,hr.ne',ENNReal.toReal_ofReal
        (mul_nonneg hr.le (Real.exp_pos _).le),Complex.real_smul,Complex.ofReal_mul,
        Complex.ofReal_exp,Complex.ofReal_neg,mul_assoc,← Complex.exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem ht]
      simp [exponentialPDF,exponentialPDFReal,gammaPDFReal,ht]
  have hn : (z-r).re < 0 := by simpa using sub_neg.mpr hz
  rw [h,integral_withDensity_eq_integral_toReal_smul hm hf,he,integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_complex_Ioi hn]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,← neg_sub (r:ℂ) z,neg_div_neg_eq,
    ← mul_div_assoc,mul_one]

theorem char_exp {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (expMeasure r) t = (r:ℂ)/(r-t*Complex.I) := by
  rw [charFun_apply_real,← exp_transform hr (by simpa using hr : ((t:ℂ)*Complex.I).re < r)]
  congr 1
  funext x
  congr 1
  ring

theorem char_step (a : Rate) (t : ℝ) :
    charFun (stepLaw a) t =
      ((1-a.val:ℝ):ℂ)/(1-a.val-t*Complex.I) * (a.val:ℂ)/(a.val+t*Complex.I) := by
  have he : charFun (stepLaw a) t = charFun (leftLaw a) t * charFun (rightLaw a) (-t) := by
    simp only [stepLaw,pairLaw,charFun_apply_real]
    rw [integral_map measurable_difference.aemeasurable (by fun_prop),← integral_prod_mul]
    congr 1
    funext x
    rw [← Complex.exp_add,difference,Complex.ofReal_sub,Complex.ofReal_neg]
    congr 1
    ring
  rw [he,leftLaw,rightLaw,char_exp (sub_pos.mpr a.property.2),char_exp a.property.1]
  push_cast
  ring

end
end KPZ.Reference
