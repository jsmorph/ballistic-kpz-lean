module

public import KPZ.Tests.Limit
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Set

theorem price_support {Λ : ℕ} {x : ℝ} (hΛ : 0 < Λ) (hx : |x| < (Λ:ℝ)^10) :
    ∃ p, V Λ p = Penalty.shape Λ x + p*x := by
  let D := Set.Icc (-(Λ:ℝ)^10) ((Λ:ℝ)^10)
  have hx' : x ∈ interior D := by unfold D; rw [interior_Icc]; exact abs_lt.mp hx
  let f := Penalty.shape Λ
  have hc : ConcaveOn ℝ D f := shape_concave hΛ
  let a := derivWithin f (Ioi x) x
  let b := derivWithin f (Iio x) x
  have ha : HasDerivWithinAt f a (Ioi x) x := by
    simpa [a,derivWithin.neg] using
      (hc.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx').neg
  have hb : HasDerivWithinAt f b (Iio x) x := by
    simpa [b,derivWithin.neg] using
      (hc.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hx').neg
  have hab : a ≤ b := by
    simpa [a,b,derivWithin.neg] using hc.neg.leftDeriv_le_rightDeriv_of_mem_interior hx'
  refine ⟨-a,le_antisymm (V_le ?_) (le_V hΛ _ hx.le)⟩
  intro y hy
  change f y + -a*y ≤ f x + -a*x
  rcases lt_trichotomy x y with h|h|h
  · have he := hc.slope_le_of_hasDerivWithinAt_Ioi (abs_le.mp hx.le) (abs_le.mp hy) h ha
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at he
    linarith only [he]
  · exact h ▸ le_rfl
  have he := hab.trans (hc.le_slope_of_hasDerivWithinAt_Iio
    (abs_le.mp hy) (abs_le.mp hx.le) h hb)
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at he
  linarith only [he]

variable {c : Setup} {P J R T t r : ℕ}

theorem Strategy.penalty_bound (a : Strategy c P t r) (ht : 0 < t)
    (hu : |pace c * (a.meanJ/t)| < (c.Λ:ℝ)^10) :
    penalty c (a.meanJ/t) ≤ (a.meanQ+a.meanE)/t := by
  obtain ⟨p,hp⟩ := price_support c.valid hu
  have h := a.tilt_bound ht p
  rw [hp,add_mul] at h
  have ht' : (0:ℝ) < t := by positivity
  have hk := tick_pos c
  have he : p * (pace c * (a.meanJ/t)) * (t*tick c) = p*c.f.drift*a.meanJ := by
    unfold pace
    field_simp
  rw [he] at h
  rw [penalty,div_mul_eq_mul_div,div_le_div_iff₀ c.positive ht',Penalty.deficit]
  linarith only [h]

theorem drift_le (c : Setup) : c.f.drift.natAbs ≤ c.f.layers := by
  have hs : (c.f.drift:ℝ) ≤ c.f.layers := by
    rw [← c.scale.winds]
    exact mul_le_of_le_one_left (by positivity) ((le_abs_self _).trans c.step)
  have h : c.f.drift ≤ (c.f.layers:ℤ) := by exact_mod_cast hs
  have := c.drift
  omega

theorem padding_small (c : Setup) (hs : Spacing J P) (T : ℕ) :
    span c T < (T+buffer P)*c.f.layers := by
  have h₁ := drift_le c
  have h₂ := c.layers
  have h₃ : 186042 < buffer P := by
    have := hs.large
    have := hs.wide
    unfold buffer nodeRadius Junction.radius
    omega
  have h₄ := Nat.mul_lt_mul_of_pos_right h₃ h₂
  rw [Nat.add_mul T,span]
  apply Nat.add_lt_add_left
  refine lt_of_le_of_lt ?_ h₄
  have hh : c.f.layers+c.f.drift.natAbs+1 ≤ 3*c.f.layers := by omega
  unfold padding
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 31007 hh)).trans_eq (by ring)

theorem Policy.mean_space (a : Policy c P T R) : |a.meanJ*c.f.drift| ≤ span c T := by
  have h (ω : Inputs) : |(a.j ω:ℝ)*c.f.drift| ≤ span c T := by
    have hb := ((a.valid ω).travel).bound
    simpa only [Int.cast_mul] using Penalty.abs_cast_iff.mpr hb
  rw [meanJ,← integral_mul_const]
  exact abs_integral_le_integral_abs.trans ((integral_mono
    (a.integrable_j.mul_const _).abs (integrable_const _) h).trans_eq (by simp))

theorem Policy.interior (a : Policy c P T R) (hs : Spacing J P) :
    |pace c * (a.meanJ/(T+buffer P:ℕ))| < (c.Λ:ℝ)^10 := by
  have hb := buffer_pos P
  have hτ := tau_real_pos c.valid
  have hl := c.layers
  have he : pace c * (a.meanJ/(T+buffer P:ℕ)) * (tau c.Λ:ℝ) =
      a.meanJ*c.f.drift / ((T+buffer P:ℕ)*c.f.layers:ℕ) := by
    unfold pace tick
    rw [Nat.cast_mul]
    field_simp
  have hd := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((T+buffer P)*c.f.layers))
  rw [← velocity_lt_iff c.valid,he,abs_div,hd,
    div_lt_one (by positivity)]
  exact a.mean_space.trans_lt (Nat.cast_lt.mpr (padding_small c hs T))

theorem repeated_test (a : Policy c P T R) (hs : Spacing J P) (ht : buffer P ≤ T) :
    penalty c (a.meanJ/(T+buffer P:ℕ)) ≤ (a.meanQ+bufferError P T R)/(T+buffer P:ℕ) := by
  have hb := buffer_pos P
  have h := (a.includeBuffer hs ht).penalty_bound (by omega) (a.interior hs)
  exact h.trans (div_le_div_of_nonneg_right (add_le_add le_rfl a.extra_mean) (by positivity))

theorem mean_nonnegative (a : Policy c P T R) (hs : Spacing J P) (ht : buffer P ≤ T) :
    0 ≤ a.meanQ + bufferError P T R := by
  have hb := buffer_pos P
  exact ((a.includeBuffer hs ht).nonnegative (by omega)).trans
    (add_le_add le_rfl a.extra_mean)

end
end KPZ.Tests
