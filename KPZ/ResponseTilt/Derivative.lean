module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

namespace KPZ.ResponseTilt

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {Ω : Type*} {G Z D : Ω → ℝ}

private def weighted (G Z D : Ω → ℝ) (p : ℝ) (w : Ω) :=
  G w * exp (p * Z w - p^2 * D w)

private def first (G Z D : Ω → ℝ) (p : ℝ) (w : Ω) :=
  weighted G Z D p w * (Z w - 2*p*D w)

private def second (G Z D : Ω → ℝ) (p : ℝ) (w : Ω) :=
  weighted G Z D p w * ((Z w - 2*p*D w)^2 - 2*D w)

private theorem weighted_deriv (w : Ω) (p : ℝ) :
    HasDerivAt (fun x => weighted G Z D x w) (first G Z D p w) p := by
  have h := ((hasDerivAt_id' p).mul_const (Z w)).sub
    (((hasDerivAt_id' p).pow 2).mul_const (D w))
  convert h.exp.const_mul (G w) using 1
  · rfl
  norm_num [first,weighted]
  ring

private theorem first_deriv (w : Ω) (p : ℝ) :
    HasDerivAt (fun x => first G Z D x w) (second G Z D p w) p := by
  have h := (hasDerivAt_const p (Z w)).sub (((hasDerivAt_id' p).const_mul 2).mul_const (D w))
  convert (weighted_deriv (G := G) (Z := Z) (D := D) w p).mul h using 1
  · rfl
  simp only [second,first,Pi.sub_apply]
  ring

private theorem envelope (w : Ω) {p : ℝ} (hp : |p| < 1) :
    ‖first G Z D p w‖ ≤ 6*(|G w| * exp (3*(|Z w|+|D w|))) ∧
    ‖second G Z D p w‖ ≤ 6*(|G w| * exp (3*(|Z w|+|D w|))) := by
  let V := exp (|Z w|+|D w|)
  have hV : 1 ≤ V := one_le_exp (by positivity)
  have ht : |Z w| + |D w| ≤ V := by
    unfold V
    linarith [add_one_le_exp (|Z w|+|D w|)]
  have hs : |Z w - 2*p*D w| ≤ 2*V := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right hp.le (abs_nonneg (D w)), abs_nonneg (Z w)]
  have hq : |(Z w - 2*p*D w)^2 - 2*D w| ≤ 6*V^2 := by
    apply (abs_sub _ _).trans
    rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hs 2, abs_nonneg (Z w),
      le_self_pow₀ hV (by decide : 2 ≠ 0)]
  have hb : exp (p * Z w - p^2 * D w) ≤ V := by
    apply exp_le_exp.mpr
    apply (le_abs_self _).trans
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_pow]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp.le)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hp.le))
  have hw : |weighted G Z D p w| ≤ |G w| * V := by
    rw [weighted, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hx : 6*(|G w| * exp (3*(|Z w|+|D w|))) = |G w| * V * (6*V^2) := by
    rw [show exp (3*(|Z w|+|D w|)) = V^3 by
      simpa [V] using exp_nat_mul (|Z w|+|D w|) 3]
    ring
  rw [hx, first, second, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have hV' := zero_le_one.trans hV
  exact ⟨mul_le_mul hw (by linarith [le_self_pow₀ hV (by decide : 2 ≠ 0)])
    (abs_nonneg _) (by positivity), mul_le_mul hw hq (abs_nonneg _) (by positivity)⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}
  (hG : MemLp G 2 μ) (hZ : Measurable Z) (hD : Measurable D)
  (he : ∀ u : ℝ, 0 ≤ u → Integrable (fun w => exp (u*(|Z w|+|D w|))) μ)

include hG hZ hD he

private theorem weighted_abs {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun w => |G w| * exp (u*(|Z w|+|D w|))) μ := by
  have h : MemLp (fun w => exp (u*(|Z w|+|D w|))) 2 μ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    simp only [sq, ← exp_add, ← add_mul]
    exact he (u+u) (by positivity)
  exact hG.abs.integrable_mul h

theorem tilt_integrable (p : ℝ) :
    Integrable (fun w => G w * exp (p * Z w - p^2 * D w)) μ := by
  have hm : Measurable (fun w => exp (p * Z w - p^2 * D w)) := by fun_prop
  apply (weighted_abs hG hZ hD he (by positivity : 0 ≤ |p| + p^2)).mono'
    (hG.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  refine Eventually.of_forall fun w => ?_
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p)]
  linarith [mul_nonneg (abs_nonneg p) (abs_nonneg (D w)),
    mul_nonneg (sq_nonneg p) (abs_nonneg (Z w))]


private theorem first_at {p : ℝ} (hp : |p| < 1) :
    Integrable (first G Z D p) μ ∧
    HasDerivAt (fun x => ∫ w, weighted G Z D x w ∂μ) (∫ w, first G Z D p w ∂μ) p := by
  have hm : Measurable (fun w => Z w - 2*p*D w) := by fun_prop
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weighted G Z D) (F' := first G Z D)
    (isOpen_lt continuous_abs continuous_const |>.mem_nhds hp)
    (Eventually.of_forall fun x => (tilt_integrable hG hZ hD he x).aestronglyMeasurable)
    (tilt_integrable hG hZ hD he p) ?_ ?_
    ((weighted_abs hG hZ hD he (by norm_num : (0:ℝ) ≤ 3)).const_mul 6)
    (Eventually.of_forall fun w x _ => weighted_deriv w x)
  · exact (tilt_integrable hG hZ hD he p).aestronglyMeasurable.mul hm.aestronglyMeasurable
  exact Eventually.of_forall fun w x hx => (envelope (G := G) (D := D) (Z := Z) w hx).1

private theorem at_zero :
    Integrable (fun w => G w * ((Z w)^2 - 2*D w)) μ ∧
    HasDerivAt (fun p => ∫ w, first G Z D p w ∂μ)
      (∫ w, G w * ((Z w)^2 - 2*D w) ∂μ) 0 := by
  have hp : |(0:ℝ)| < 1 := by norm_num
  have hm : Measurable (fun w => (Z w)^2 - 2*D w) := by fun_prop
  have hz : second G Z D 0 = fun w => G w * ((Z w)^2 - 2*D w) := by
    ext w
    simp [second,weighted]
  rw [← hz]
  have hs : {x : ℝ | |x| < 1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hp
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := first G Z D) (F' := second G Z D) hs
    ((show ∀ᶠ x in 𝓝 (0:ℝ), |x| < 1 from hs).mono fun _ h =>
      (first_at hG hZ hD he h).1.aestronglyMeasurable)
    (first_at hG hZ hD he hp).1 ?_ ?_
    ((weighted_abs hG hZ hD he (by norm_num : (0:ℝ) ≤ 3)).const_mul 6)
    (Eventually.of_forall fun w x _ => first_deriv w x)
  · rw [hz]
    exact hG.aestronglyMeasurable.mul hm.aestronglyMeasurable
  exact Eventually.of_forall fun w x hx => (envelope (G := G) (D := D) (Z := Z) w hx).2

theorem derivative_integrable : Integrable (fun w => G w * ((Z w)^2 - 2*D w)) μ :=
  (at_zero hG hZ hD he).1

theorem derivative :
    HasDerivAt (deriv (fun p : ℝ => ∫ w, G w * exp (p * Z w - p^2 * D w) ∂μ))
      (∫ w, G w * ((Z w)^2 - 2*D w) ∂μ) 0 := by
  apply (at_zero hG hZ hD he).2.congr_of_eventuallyEq
  have hs : {x : ℝ | |x| < 1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
  filter_upwards [hs] with p hp
  exact (first_at hG hZ hD he hp).2.deriv

end
end KPZ.ResponseTilt
