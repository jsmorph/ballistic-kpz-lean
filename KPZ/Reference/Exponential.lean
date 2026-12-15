module

public import KPZ.Reference.Column

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

def weight (s x : ℝ) := ENNReal.ofReal (exp (s*x))

@[fun_prop] theorem measurable_weight (s : ℝ) : Measurable (weight s) := by
  unfold weight
  fun_prop

@[simp] theorem weight_zero (s : ℝ) : weight s 0 = 1 := by simp [weight]

theorem weight_add (s x y : ℝ) : weight s (x+y) = weight s x * weight s y := by
  rw [weight,weight,weight,mul_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem weight_le {s x y : ℝ} (hs : 0 ≤ s) (h : x ≤ y) : weight s x ≤ weight s y :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs))

theorem tilt_density {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (x : ℝ) :
    exponentialPDF r x * weight (r-u) x = ENNReal.ofReal (r/u) * exponentialPDF u x := by
  by_cases hx : 0 ≤ x
  · simp only [exponentialPDF,exponentialPDFReal,gammaPDFReal,hx,ite_eq_left,sub_self,
      Real.rpow_one,Gamma_one,div_one,Real.rpow_zero,mul_one,weight]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc,← exp_add,show -(r*x)+(r-u)*x = -(u*x) by ring]
    field_simp
  simp [exponentialPDF,exponentialPDFReal,gammaPDFReal,hx]

theorem tilt_exp {r u : ℝ} (hr : 0 < r) (hu : 0 < u) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, weight (r-u) x * f x ∂expMeasure r) =
      ENNReal.ofReal (r/u) * ∫⁻ x, f x ∂expMeasure u := by
  have he (a : ℝ) : expMeasure a = volume.withDensity (exponentialPDF a) := rfl
  have hm (a : ℝ) : Measurable (exponentialPDF a) :=
    (measurable_exponentialPDFReal _).ennreal_ofReal
  rw [he,he,lintegral_withDensity_eq_lintegral_mul _
      (g := fun x => weight (r-u) x * f x) (hm r) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (hm u) hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,← mul_assoc,tilt_density hr hu]

theorem weight_exp {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    (∫⁻ x, weight (r-u) x ∂expMeasure r) = ENNReal.ofReal (r/u) := by
  have := isProbabilityMeasure_expMeasure hu
  simpa using tilt_exp hr hu (measurable_const (a := (1:ℝ≥0∞)))

theorem vertical_transform (a b : Rate) (m : ℕ) (j : ℤ) :
    (∫⁻ w, weight (a.val-b.val) (vertical m j w) ∂process a) =
      ENNReal.ofReal ((a.val/b.val)^m) := by
  induction m with
  | zero =>
    simp [vertical,height,ascend,profile]
  | succ m ih =>
    let s := a.val-b.val
    have h := (column_law a j).lintegral_comp (f := fun w =>
      weight s w.1 * weight s (vertical m j w.2)) (by fun_prop)
    simp only [vertical_succ,weight_add]
    rw [h,lintegral_prod_mul (g := fun w => weight s (vertical m j w))
      (measurable_weight s).aemeasurable (by fun_prop)]
    unfold s rightLaw
    rw [weight_exp a.property.1 b.property.1,ih,pow_succ',ENNReal.ofReal_mul
      (div_nonneg a.property.1.le b.property.1.le)]


def factor (a b : Rate) := (1-a.val)/(1-b.val) * (a.val/b.val)

theorem factor_pos (a b : Rate) : 0 < factor a b :=
  mul_pos (div_pos (sub_pos.mpr a.property.2) (sub_pos.mpr b.property.2))
    (div_pos a.property.1 b.property.1)

theorem tilt_step (a b : Rate) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, weight (b.val-a.val) x * f x ∂stepLaw a) =
      ENNReal.ofReal (factor a b) * ∫⁻ x, f x ∂stepLaw b := by
  have ha := sub_pos.mpr a.property.2
  have hb := sub_pos.mpr b.property.2
  have hw : Measurable (fun x => weight (b.val-a.val) x * f x) := by fun_prop
  have he (x y : ℝ) : weight (b.val-a.val) (x-y) =
      weight (1-a.val-(1-b.val)) x * weight (a.val-b.val) y := by
    rw [weight,weight,weight,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    ring
  let g := fun x y => f (x-y)
  have hg : Measurable (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
  have ht (x : ℝ) :
      (∫⁻ y, weight (b.val-a.val) (difference (x,y)) * f (difference (x,y)) ∂rightLaw a) =
      ENNReal.ofReal (a.val/b.val) * (weight (1-a.val-(1-b.val)) x *
        ∫⁻ y, g x y ∂rightLaw b) := by
    simp only [difference,he,mul_assoc,rightLaw,g]
    rw [lintegral_const_mul _ (by fun_prop),
      tilt_exp a.property.1 b.property.1 (f := fun y => f (x-y)) (by fun_prop),mul_left_comm]
  unfold stepLaw pairLaw
  rw [lintegral_map hw measurable_difference,lintegral_map hf measurable_difference,
    lintegral_prod _ (by fun_prop),lintegral_prod _ (by fun_prop)]
  simp_rw [ht]
  unfold leftLaw
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    tilt_exp ha hb (f := fun x => ∫⁻ y, g x y ∂rightLaw b) hg.lintegral_prod_right,
    ← mul_assoc,mul_comm (ENNReal.ofReal (a.val/b.val)),factor,
    ENNReal.ofReal_mul (div_nonneg ha.le hb.le)]
  rfl

end
end KPZ.Reference
