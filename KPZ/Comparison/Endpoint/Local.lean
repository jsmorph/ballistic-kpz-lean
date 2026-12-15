module

public import KPZ.Comparison.Endpoint.Bounds

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

structure Hypotheses : Prop where
  angle : AngularContraction
  centered : CenteredTail
  growth : BetaGrowth
  loss : SuperlinearLoss

theorem Hypotheses.window (h : Hypotheses) : WindowTail :=
  ((h.centered.near h.angle (near_mean h.angle h.centered h.growth)).fan h.growth).window h.growth

theorem Hypotheses.uniform (h : Hypotheses) : ∃ c : ℝ, 0 < c ∧ Uniform c :=
  Endpoint.uniform h.angle h.centered h.growth

theorem Bounds.bottom (h : Bounds b t c α E ω) (hc : 0 < c) (he : 0 ≤ E) (y : ℤ) :
    -E ≤ cost b t ω 0 y := by
  by_cases hy : reaches b ω 0 y
  · obtain ⟨h₁,h₂⟩ := h.lower _ hy
    linarith only [h₂,mul_nonneg (lowerFactor_pos hc).le (radial_nonneg h₁)]
  simp [reaches] at hy
  simp only [cost,hy,WithBot.unbotD_bot,Nat.cast_zero,sub_zero]
  exact (neg_nonpos.mpr he).trans (mul_nonneg speed_pos.le t.coe_nonneg)

theorem power_mono (hr : 1 ≤ r) (hC : 0 ≤ C) (h : C ≤ D) (hp : p ≤ q) :
    C*r^p ≤ D*r^q :=
  mul_le_mul h (rpow_le_rpow_of_exponent_le hr hp) (rpow_nonneg (zero_le_one.trans hr) _)
    (hC.trans h)

theorem raw_error (hδ : 0 < δ) (hr : 1 ≤ r)
    (ht : ¬(T ≤ t ∧ r ≤ (t : ℝ)^δ)) :
    3*exp 1*t+r ≤ (3*exp 1*((T:ℝ)+1)+1)*r^max 1 (1/δ) := by
  have he := large_parameter hδ (le_max_right 1 (1/δ)) hr ht
  have hr' := rpow_le_rpow_of_exponent_le hr (le_max_left 1 (1/δ))
  rw [rpow_one] at hr'
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*exp 1),hr']

theorem Hypotheses.bottom (h : Hypotheses) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ T t : ℝ≥0, t ≤ T → ∀ r : ℝ, 1 ≤ r →
      ∀ (b : Bool) (x : ℤ), Except (clocks t) (C*exp (-r))
        (fun ω => ∀ y, -(C*r^p*beta T) ≤ cost b t ω x y) := by
  obtain ⟨c,hc,hu⟩ := h.uniform
  obtain ⟨C,p,δ,hC,hp,hδ,hu⟩ := hu (1/2) (by norm_num) le_rfl
  obtain ⟨S,hu⟩ := eventually_atTop.mp (hu.and (eventually_gt_atTop 0))
  let D := max C (3*exp 1*((S:ℝ)+1)+1)
  let q := max p (max 1 (1/δ))
  have hD : C ≤ D := le_max_left _ _
  have hq : p ≤ q := le_max_left _ _
  refine ⟨D,q,hC.trans_le hD,hp.trans_le hq,?_⟩
  intro T t ht r hr b x
  have hr₀ := zero_lt_one.trans_le hr
  by_cases ht' : S ≤ t ∧ r ≤ (t : ℝ)^δ
  · obtain ⟨hu,ht₀⟩ := hu _ ht'.1
    apply (((hu _ hr ht'.2 b).pull (fromSiteAt_law x t)).mono
      (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).imp
    intro ω hw y
    have hi : 0 ≤ slabError C p r t := by unfold slabError; have := beta_pos t; positivity
    have hh := hw.bottom hc hi (y-x)
    rw [cost_shift,zero_add,sub_add_cancel] at hh
    unfold slabError at hh
    rw [mul_right_comm] at hh
    exact (neg_le_neg (mul_le_mul (power_mono hr hC.le hD hq) (beta_mono ht₀ ht)
      (beta_pos _).le (by have := hC.trans_le hD; positivity))).trans hh
  · have hd : 3*exp 1 ≤ D := le_trans (by
      linarith [mul_nonneg (by positivity : 0 ≤ 3*exp 1) S.coe_nonneg] :
      3*exp 1 ≤ 3*exp 1*((S:ℝ)+1)+1) (le_max_right _ _)
    apply ((raw b x r t).mono (mul_le_mul_of_nonneg_right hd (exp_pos _).le)).imp
    intro ω hw y
    have he : 3*exp 1*t+r ≤ D*r^q := (raw_error hδ hr ht').trans
      (power_mono hr (by positivity) (le_max_right _ _) (le_max_right _ _))
    exact (neg_le_neg (he.trans (le_mul_of_one_le_right
      (by have := hC.trans_le hD; positivity) (beta_one_le T)))).trans
        (hw.bound (by positivity) t y)

end
end KPZ.Comparison.Endpoint
