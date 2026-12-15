module

public import KPZ.Reference.Transform

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Complex (I)

def duration (a : Rate) (s : ℝ) := s/(a.val*(1-a.val))

def shift (a : Rate) (s : ℝ) := (2*a.val-1)*duration a s

def mixture (a : Rate) (x : ℝ × ℝ) :=
  √(2*duration a x.1)*x.2 + shift a x.1

@[fun_prop] theorem measurable_mixture (a : Rate) : Measurable (mixture a) := by
  unfold mixture shift duration
  fun_prop

theorem duration_nonneg (a : Rate) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ duration a s :=
  div_nonneg hs (mul_nonneg a.property.1.le (sub_nonneg.mpr a.property.2.le))

theorem ae_nonneg : ∀ᵐ s ∂expMeasure 1, 0 ≤ s :=
  ae_iff.mpr (by simpa [Set.Iio] using expMeasure_Iio_zero 1)

def exponent (a : Rate) (t : ℝ) : ℂ :=
  (t*(2*(a.val:ℂ)-1)*I-(t:ℂ)^2)/(a.val*(1-(a.val:ℂ)))

theorem exponent_lt (a : Rate) (t : ℝ) : (exponent a t).re < 1 := by
  have ha := a.property.1
  have hb := sub_pos.mpr a.property.2
  have he : exponent a t =
      (t*(2*a.val-1)/(a.val*(1-a.val)):ℝ)*I - ((t^2/(a.val*(1-a.val)):ℝ):ℂ) := by
    unfold exponent
    push_cast
    ring
  rw [he]
  simp only [Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Complex.ofReal_re,
    zero_sub]
  exact lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) one_pos

theorem conditional_char (a : Rate) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, Complex.exp (t*(mixture a (s,x):ℂ)*I) ∂gaussianReal 0 1) =
      Complex.exp (exponent a t*s) := by
  let b := √(2*duration a s)
  have he : (fun x => mixture a (s,x)) = (fun x => x+shift a s) ∘ fun x => b*x := rfl
  have hm : Measurable (fun x => mixture a (s,x)) := by fun_prop
  change (∫ x, Complex.exp (t*((fun x => mixture a (s,x)) x:ℂ)*I) ∂gaussianReal 0 1) = _
  rw [← integral_map hm.aemeasurable
    (show AEStronglyMeasurable (fun y : ℝ => Complex.exp (t*(y:ℂ)*I)) _ by fun_prop),
    ← charFun_apply_real,he,← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_add_const,charFun_map_mul,charFun_gaussianReal,← Complex.exp_add]
  have hb : (b:ℂ)^2 = (2:ℂ)*duration a s := by
    norm_cast
    exact Real.sq_sqrt (mul_nonneg (by norm_num) (duration_nonneg a hs))
  congr 1
  rw [Real.inner_apply]
  push_cast
  rw [mul_pow,hb]
  unfold exponent shift duration
  push_cast
  ring

theorem exponent_transform (a : Rate) (t : ℝ) :
    1/(1-exponent a t) = charFun (stepLaw a) t := by
  have he : (a.val:ℂ)*(1-a.val) ≠ 0 := by
    norm_cast
    exact (mul_pos a.property.1 (sub_pos.mpr a.property.2)).ne'
  rw [char_step,exponent,sub_div' he,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
  push_cast
  congr 1
  · ring
  · linear_combination (t:ℂ)^2 * Complex.I_sq

theorem mixture_law (a : Rate) :
    MeasurePreserving (mixture a) ((expMeasure 1).prod (gaussianReal 0 1)) (stepLaw a) := by
  refine ⟨measurable_mixture a,Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_apply_real,integral_map (measurable_mixture a).aemeasurable (by fun_prop),
    integral_prod,← exponent_transform]
  · have he := exp_transform (r := 1) one_pos (exponent_lt a t)
    rw [Complex.ofReal_one] at he
    exact (integral_congr_ae (ae_nonneg.mono fun _ hs => conditional_char a t hs)).trans he
  · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

end
end KPZ.Reference
