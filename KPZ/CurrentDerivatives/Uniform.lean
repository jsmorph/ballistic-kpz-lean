module

public import KPZ.CurrentDerivatives.Convergence

@[expose] public section

namespace KPZ.CurrentDerivatives

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ContDiff
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift ThreeJump Set
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}
  {a c d p q r s t u R L C D M K : ℝ} {i j k m n : ℕ} {x y v z : Slopes}

variable {A T : ℝ≥0}

private theorem exponent (hC : 1 ≤ C) (hp : 1 ≤ p) :
    ∃ d : ℝ, 0 < d ∧ ∀ R : ℝ, C ≤ R → d*R^d ≤ (R/C)^(1/p)/8 := by
  have hc := zero_lt_one.trans_le hC
  have ha : 0 < 1/p := by positivity
  have hb : 0 < 1 / (C^(1/p)*8) := by positivity
  let d := min (1/p) (1/(C^(1/p)*8))
  refine ⟨d,lt_min ha hb,fun R hr => ?_⟩
  have hr' := hC.trans hr
  have hz := zero_lt_one.trans_le hr'
  apply (mul_le_mul (min_le_right _ _) (rpow_le_rpow_of_exponent_le hr' (min_le_left _ _))
    (by positivity) hb.le).trans
  rw [Real.div_rpow hz.le hc.le]
  exact le_of_eq (by ring)

namespace Bounds

variable (b : Bounds σ ν m A T)

theorem small_window (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {τ : Time}, τ.val ≤ T → ∀ {x : Slopes}, ‖x‖ ≤ A →
      ∀ {R : ℝ}, 0 ≤ R → R ≤ b.radius τ 1 →
        ‖iteratedFDeriv ℝ k (finiteMean σ ν τ m R) x‖ ≤ M * scale τ m k := by
  have hc := zero_lt_one.trans_le b.large
  have hh := constant_nonneg k
  have hk := b.pos
  refine ⟨(√b.C)^k * (constant k * b.K),by positivity,?_⟩
  intro τ ht x hx R hR hr
  apply (b.window_derivative ht hR hr (b.radius_pos τ le_rfl) hx k).trans_eq
  rw [radius,one_rpow,mul_one,sqrt_mul hc.le,mul_pow,scale]
  ring

include b in
theorem derivative_estimate (k : ℕ) :
    ∃ H d : ℝ, 0 < H ∧ 0 < d ∧ ∀ {τ : Time}, τ.val ≤ T → ∀ {x : Slopes}, ‖x‖ < A →
      ‖iteratedFDeriv ℝ k (fullMean σ ν τ m) x‖ ≤ H * scale τ m k ∧
      ∀ R : ℝ, 0 ≤ R →
      ‖iteratedFDeriv ℝ k (fullMean σ ν τ m) x -
        iteratedFDeriv ℝ k (finiteMean σ ν τ m (R*canonicalWidth τ)) x‖ ≤
          H * scale τ m k * exp (-d*R^d) := by
  obtain ⟨D,hD,hd⟩ := b.full_estimate k
  obtain ⟨M,hM,hm⟩ := b.small_window k
  obtain ⟨d,hd',he⟩ := exponent b.large b.power
  have hc := zero_lt_one.trans_le b.large
  have hp := zero_lt_one.trans_le b.power
  let H := D + M + M
  have hh : 0 < H := by unfold H; positivity
  have ha : H ≤ H * exp (1/8) := le_mul_of_one_le_right hh.le (one_le_exp (by norm_num))
  refine ⟨H * exp (1/8),d,by positivity,hd',?_⟩
  intro τ ht x hx
  have hw := canonicalWidth_pos τ
  have hs := scale_pos τ m k
  have hu : ‖iteratedFDeriv ℝ k (fullMean σ ν τ m) x‖ ≤ (D+M)*scale τ m k := by
    apply (norm_le_norm_sub_add _ (iteratedFDeriv ℝ k
      (finiteMean σ ν τ m (b.radius τ 1)) x)).trans
    rw [add_mul]
    exact add_le_add ((hd ht (u := 1) le_rfl hx).trans (mul_le_of_le_one_right
      (by positivity) (exp_le_one_iff.mpr (by norm_num))))
      (hm ht hx.le (b.radius_pos τ le_rfl).le le_rfl)
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right hM).trans ha) hs.le),fun R hR => ?_⟩
  rcases le_total R b.C with h|h
  · apply (norm_sub_le _ _).trans
    have hr : R*canonicalWidth τ ≤ b.radius τ 1 := by
      rw [radius,one_rpow,mul_one]
      exact mul_le_mul_of_nonneg_right h hw.le
    apply (add_le_add hu (hm ht hx.le (by positivity) hr)).trans
    have hz := (mul_le_mul_of_nonneg_left (rpow_le_rpow hR h hd'.le) hd'.le).trans
      (he b.C le_rfl)
    rw [div_self hc.ne',one_rpow] at hz
    rw [← add_mul,mul_right_comm H,mul_assoc (H * _),← exp_add]
    exact le_mul_of_one_le_right (mul_nonneg hh.le hs.le)
      (one_le_exp (by linarith only [hz]))
  let u := (R/b.C)^(1/b.p)
  have h₁ : 1 ≤ u := one_le_rpow ((one_le_div hc).mpr h) (by positivity)
  have h₂ : b.radius τ u = R * canonicalWidth τ := by
    unfold radius u
    rw [← Real.rpow_mul (div_nonneg hR hc.le),
      one_div,inv_mul_cancel₀ hp.ne',rpow_one,mul_div_cancel₀ _ hc.ne']
  rw [← h₂]
  apply (hd ht h₁ hx).trans
  have h₃ : D ≤ H := by unfold H; linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h₃.trans ha) hs.le)
    (exp_monotone (by rw [neg_div,neg_mul]; exact neg_le_neg (he R h)))
    (exp_pos _).le (by positivity)

end Bounds

end
end KPZ.CurrentDerivatives
