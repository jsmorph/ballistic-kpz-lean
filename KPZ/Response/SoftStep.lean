module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace KPZ

open Real
noncomputable section

namespace Response

structure Weights (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  pos : 0 < a+b

def softStep (τ a b u : ℝ) := τ * log (a + b*exp (u/τ))

def weight (τ a b u : ℝ) := b*exp (u/τ) / (a + b*exp (u/τ))

def curvature (τ a b u : ℝ) :=
  weight τ a b u * (1-weight τ a b u) / τ

variable {a b τ : ℝ}

theorem Weights.denom (h : Weights a b) (τ u : ℝ) : 0 < a + b*exp (u/τ) := by
  rcases h.right.eq_or_lt with he|he
  · rw [← he,zero_mul,add_zero]
    linarith [h.pos]
  exact add_pos_of_nonneg_of_pos h.left (by positivity)

theorem Weights.weight_bound (h : Weights a b) (τ u : ℝ) : 0 ≤ weight τ a b u ∧
    weight τ a b u ≤ 1 := by
  unfold weight
  have hd := h.denom τ u
  exact ⟨div_nonneg (mul_nonneg h.right (exp_pos _).le) hd.le,
    (div_le_one hd).mpr (le_add_of_nonneg_left h.left)⟩

theorem Weights.curvature_bound (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    |curvature τ a b u| ≤ 1/τ := by
  obtain ⟨hl,hu⟩ := h.weight_bound τ u
  have he := sub_nonneg.mpr hu
  rw [curvature,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right hl (by linarith)).trans hu) hτ.le

theorem Weights.hasDeriv_softStep (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    HasDerivAt (softStep τ a b) (weight τ a b u) u := by
  have hd := h.denom τ u
  have he := (((hasDerivAt_id' u).div_const τ).exp.const_mul b).const_add a
  convert (he.log hd.ne').const_mul τ using 1
  · rfl
  unfold weight
  field_simp

theorem Weights.hasDeriv_weight (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    HasDerivAt (weight τ a b) (curvature τ a b u) u := by
  have hd := h.denom τ u
  have he := ((hasDerivAt_id' u).div_const τ).exp.const_mul b
  convert he.div (he.const_add a) hd.ne' using 1
  · rfl
  unfold curvature weight
  field_simp

private theorem mvt {f g : ℝ → ℝ} {u C : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, |x| ≤ |u| → |g x| ≤ C) : |f u - f 0| ≤ C * |u| := by
  have hx (x : ℝ) : x ∈ Metric.closedBall 0 |u| ↔ |x| ≤ |u| := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  have hl := (convex_closedBall (0:ℝ) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt)
    (fun x h => by rw [Real.norm_eq_abs]; exact hg x ((hx x).mp h))
    ((hx 0).mpr (by simp)) ((hx u).mpr le_rfl)
  simpa using hl

theorem Weights.weight_change (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    |weight τ a b u - weight τ a b 0| ≤ |u| / τ :=
  (mvt (h.hasDeriv_weight hτ) (fun x _ => h.curvature_bound hτ x)).trans_eq (by ring)

theorem Weights.curvature_change (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    |curvature τ a b u - curvature τ a b 0| ≤ |u| / τ^2 := by
  obtain ⟨h₁,h₂⟩ := h.weight_bound τ u
  obtain ⟨h₃,h₄⟩ := h.weight_bound τ 0
  have hl : |1-weight τ a b u-weight τ a b 0| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [curvature,curvature,← sub_div,
    show ∀ x y : ℝ, x*(1-x) - y*(1-y) = (x-y)*(1-x-y) from fun x y => by ring,
    abs_div,abs_mul,abs_of_pos hτ]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul (h.weight_change hτ u) hl (abs_nonneg _) (by positivity)) hτ.le).trans_eq
  ring

private theorem linear_bound {f g : ℝ → ℝ} {C : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hC : 0 < C) (hg : ∀ x, |g x - g 0| ≤ |x| / C) (u : ℝ) :
    |f u - f 0 - g 0*u| ≤ |u|^2 / C := by
  have hd (x : ℝ) : HasDerivAt (fun x => f x - g 0*x) (g x - g 0) x := by
    have hl := (hasDerivAt_id' x).const_mul (g 0)
    rw [mul_one] at hl
    exact (hf x).sub hl
  have hm := mvt hd (u := u) (C := |u|/C)
    (fun x hx => (hg x).trans (div_le_div_of_nonneg_right hx hC.le))
  simpa only [mul_zero,sub_zero,sub_right_comm (f u) (f 0),div_mul_eq_mul_div,← sq] using hm

theorem Weights.linear_bound (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    |softStep τ a b u - softStep τ a b 0 - weight τ a b 0*u| ≤ |u|^2 / τ :=
  Response.linear_bound (h.hasDeriv_softStep hτ) hτ (h.weight_change hτ) u

/-- Degree-two expansion of the smooth maximum when one group is shifted by `u`. -/
theorem Weights.taylor_bound (h : Weights a b) (hτ : 0 < τ) (u : ℝ) :
    |softStep τ a b u - softStep τ a b 0 - weight τ a b 0*u -
      curvature τ a b 0 / 2 * u^2| ≤ |u|^3 / τ^2 := by
  let f := softStep τ a b
  let g := weight τ a b
  let c := curvature τ a b 0
  have hd (x : ℝ) : HasDerivAt (fun x => f x - g 0*x - c/2*x^2)
      (g x - g 0 - c*x) x := by
    have h₁ : HasDerivAt (fun x => f x - g 0*x) (g x - g 0) x := by
      have hl := (hasDerivAt_id' x).const_mul (g 0)
      rw [mul_one] at hl
      exact (h.hasDeriv_softStep hτ x).sub hl
    have h₂ : HasDerivAt (fun x => c/2*x^2) (c*x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul (c/2) using 1
      norm_num
      ring
    exact h₁.sub h₂
  have hg := Response.linear_bound (h.hasDeriv_weight hτ) (sq_pos_of_pos hτ)
    (h.curvature_change hτ)
  have hm := mvt hd (u := u) (C := |u|^2/τ^2)
    (fun x hx => (hg x).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx _) (sq_nonneg _)))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hm
  rw [show f u - g 0*u - c/2*u^2 - f 0 = f u - f 0 - g 0*u - c/2*u^2 by ring] at hm
  exact hm.trans_eq (by ring)

end Response

end
end KPZ
