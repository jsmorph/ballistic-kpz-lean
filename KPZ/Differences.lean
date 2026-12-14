module

public import KPZ.Mean
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {B c : ℝ}

theorem integral_exp_bound (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (μ : Measure X) [IsProbabilityMeasure μ] (t : ℝ) :
    Integrable (fun x => exp (t * f x)) μ := by
  refine Integrable.of_bound ((measurable_const.mul hf).exp.aestronglyMeasurable)
    (exp (|t| * B)) (ae_of_all μ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hb x)

private theorem exp_bound_of_range (h : Measurable f) (hc : 0 ≤ c)
    (hd : ∀ x y, |f x - f y| ≤ c) (μ : Measure X) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫ x, exp (t * f x) ∂μ ≤ exp (t * (∫ x, f x ∂μ) + c ^ 2 * t ^ 2 / 2) := by
  obtain ⟨y,_⟩ := (ae_of_all μ (fun _ => trivial)).exists
  have hr : ∀ᵐ x ∂μ, f x ∈ Set.Icc (f y - c) (f y + c) := by
    refine ae_of_all μ fun x => ?_
    obtain ⟨hl,hu⟩ := abs_le.mp (hd x y)
    exact ⟨by linarith,by linarith⟩
  have hmg := (hasSubgaussianMGF_of_mem_Icc h.aemeasurable hr).mgf_le t
  unfold mgf at hmg
  have he : ((↑((‖f y + c - (f y - c)‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = c ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show f y + c - (f y - c) = c * 2 by ring,
      abs_of_nonneg (by positivity)]
    ring
  rw [he] at hmg
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hmg (exp_pos _).le)
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (ae_of_all μ fun x => by dsimp only; rw [← exp_add]; congr 1; ring))

private def prodLaw (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

private instance (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (prodLaw μ n) := by unfold prodLaw; infer_instance

private def cons {n : ℕ} (p : X × (Fin n → X)) : Fin (n+1) → X :=
  Fin.cons (α := fun _ => X) p.1 p.2

private theorem cons_law (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving cons (μ.prod (prodLaw μ n)) (prodLaw μ (n+1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm _
  have e : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm = cons := by
    funext p
    change Fin.insertNth (α := fun _ => X) 0 p.1 p.2 = _
    simp [cons]
  rw [e] at h
  exact h


theorem bounded_differences (μ : Measure X) [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (t : ℝ) {n : ℕ} {F : (Fin n → X) → ℝ} (hm : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (hd : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c) :
    ∫ x, exp (t * F x) ∂Measure.pi (fun _ => μ) ≤
      exp (t * (∫ x, F x ∂Measure.pi (fun _ => μ)) + n * c ^ 2 * t ^ 2 / 2) := by
  induction n with
  | zero =>
    have h : F = fun _ => F Fin.elim0 := funext fun x => congrArg F (Subsingleton.elim _ _)
    rw [h]
    simp
  | succ n ih =>
    let ν := prodLaw μ n
    let φ : X → (Fin n → X) → ℝ := fun x v => F (cons (x,v))
    have hμ := cons_law μ n
    have hp : Measurable (Function.uncurry φ) := hm.comp hμ.measurable
    have hφ (x : X) : Measurable (φ x) := hp.comp (measurable_const.prodMk measurable_id)
    have bφ (x : X) (v : Fin n → X) : |φ x v| ≤ B := hb _
    have hint (x : X) : Integrable (φ x) ν := Integrable.of_bound
      (hφ x).aestronglyMeasurable B (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact bφ x v)
    let g := fun x => ∫ v, φ x v ∂ν
    have hg : Measurable g := hp.stronglyMeasurable.integral_prod_right.measurable
    have bg (x : X) : |g x| ≤ B := by
      refine abs_integral_le_integral_abs.trans ?_
      simpa using integral_mono (hint x).abs (integrable_const B) (bφ x)
    have dg (x y : X) : |g x - g y| ≤ c := by
      unfold g
      rw [← integral_sub (hint x) (hint y)]
      refine abs_integral_le_integral_abs.trans ?_
      have H (v : Fin n → X) : |φ x v - φ y v| ≤ c := by
        apply hd 0
        intro j hj
        cases j using Fin.cases with
        | zero => contradiction
        | succ j => simp [cons]
      simpa using integral_mono ((hint x).sub (hint y)).abs (integrable_const c) H
    have hmean : (∫ x, F x ∂prodLaw μ (n+1)) = ∫ x, g x ∂μ := by
      rw [← integral_preserving hμ hm, integral_prod]
      exact Integrable.of_bound hp.aestronglyMeasurable B (ae_of_all _ fun p =>
        by rw [Real.norm_eq_abs]; exact hb _)
    have step (x : X) :
        ∫ v, exp (t * φ x v) ∂ν ≤ exp (t * g x) * exp (n * c ^ 2 * t ^ 2 / 2) := by
      rw [← exp_add]
      apply ih (hφ x) (bφ x)
      intro i v w he
      apply hd i.succ
      intro j hj
      cases j using Fin.cases with
      | zero => simp [cons]
      | succ j => simp [cons, he j (by simpa using hj)]
    let k := exp (n * c ^ 2 * t ^ 2 / 2)
    have he := integral_exp_bound hp (fun p => hb (cons p)) (μ.prod ν) t
    change (∫ x, exp (t * F x) ∂prodLaw μ (n+1)) ≤
      exp (t * (∫ x, F x ∂prodLaw μ (n+1)) + ↑(n+1) * c ^ 2 * t ^ 2 / 2)
    rw [hmean, ← integral_preserving hμ (f := fun x => exp (t * F x))
      (measurable_const.mul hm).exp]
    refine (integral_prod _ he).le.trans ?_
    refine (integral_mono he.integral_prod_left ((integral_exp_bound hg bg μ t).mul_const k)
      step).trans ?_
    rw [integral_mul_const]
    apply le_trans (mul_le_mul_of_nonneg_right (exp_bound_of_range hg hc dg μ t) (exp_pos _).le)
    rw [← exp_add]
    apply le_of_eq
    congr 1
    push_cast
    ring


theorem centered_differences (μ : Measure X) [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (t : ℝ) {n : ℕ} {F : (Fin n → X) → ℝ} (hm : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (hd : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c) :
    ∫ x, exp (t * (F x - ∫ y, F y ∂Measure.pi (fun _ => μ))) ∂Measure.pi (fun _ => μ) ≤
      exp (n * c ^ 2 * t ^ 2 / 2) := by
  have h := bounded_differences μ hc t hm hb hd
  simp only [mul_sub,exp_sub,integral_div]
  rw [div_le_iff₀ (exp_pos _), ← exp_add, add_comm]
  exact h

theorem absolute_differences (μ : Measure X) [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (t : ℝ) {n : ℕ} {F : (Fin n → X) → ℝ} (hm : Measurable F) (hb : ∀ x, |F x| ≤ B)
    (hd : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c) :
    ∫ x, exp (t * |F x - ∫ y, F y ∂Measure.pi (fun _ => μ)|) ∂Measure.pi (fun _ => μ) ≤
      2 * exp (n * c ^ 2 * t ^ 2 / 2) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let g := fun x => F x - ∫ y, F y ∂ν
  have hm' : Measurable g := hm.sub measurable_const
  have hb' (x) : |g x| ≤ B + |∫ y, F y ∂ν| := (abs_sub _ _).trans (add_le_add_left (hb x) _)
  have hb'' (x) : |(|g x|)| ≤ B + |∫ y, F y ∂ν| := by rw [abs_abs]; exact hb' x
  have hneg := centered_differences μ hc (-t) hm hb hd
  rw [neg_sq] at hneg
  rw [two_mul]
  refine le_trans ?_ (add_le_add (centered_differences μ hc t hm hb hd) hneg)
  rw [← integral_add (integral_exp_bound hm' hb' ν t) (integral_exp_bound hm' hb' ν (-t))]
  refine integral_mono (integral_exp_bound (continuous_abs.measurable.comp hm') hb'' ν t)
    ((integral_exp_bound hm' hb' ν t).add (integral_exp_bound hm' hb' ν (-t))) ?_
  intro x
  change exp (t * |g x|) ≤ exp (t * g x) + exp (-t * g x)
  rcases le_total 0 (g x) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

end
end KPZ
