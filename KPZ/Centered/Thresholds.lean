module

public import KPZ.Centered.Conversion

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {q p₀ δ K J r p L Z u m : ℝ}

structure Thresholds (q p Z u m : ℝ) : Prop where
  lower : 1 ≤ u
  increase : u ≤ m
  upper : 2*m ≤ Z
  square : m^2 ≤ Z
  absolute : (2*m)^q ≤ Z
  power : ((2*m)^p)^2 ≤ Z*(u^p)^2

theorem Powers.thresholds (P : Powers q p₀ δ) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ L^P.ε →
      Thresholds q P.p (P.gain L) u (P.test L u) := by
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop P.slack).eventually_ge_atTop 2]
    with L hL hd u hu he
  have hL₀ := zero_lt_one.trans_le hL
  have hu₀ := zero_lt_one.trans_le hu
  have hp := zero_lt_one.trans_le P.exponent
  have hq := zero_lt_one.trans_le P.base
  have hi : u ≤ P.test L u := le_mul_of_one_le_left hu₀.le (by linarith)
  have hm : 0 < P.test L u := hu₀.trans_le hi
  have hl : P.test L u ≤ L^(2*P.ε) := by
    rw [two_mul,rpow_add hL₀]
    exact mul_le_mul (rpow_le_rpow_of_exponent_le hL P.limit) he hu₀.le (by positivity)
  have h₁ : (2*P.test L u)^q ≤ P.gain L := by
    have hc : 2*P.test L u ≤ L^(3*P.ε) := by
      rw [show 3*P.ε=P.ε+2*P.ε by ring,rpow_add hL₀]
      exact mul_le_mul (hd.trans (rpow_le_rpow_of_exponent_le hL P.limit)) hl hm.le
        (by positivity)
    refine (rpow_le_rpow (by positivity) hc hq.le).trans ?_
    rw [← rpow_mul hL₀.le]
    exact rpow_le_rpow_of_exponent_le hL P.absolute
  refine ⟨hu,hi,(self_le_rpow_of_one_le (by linarith) P.base).trans h₁,
    (pow_le_pow_left₀ hm.le hl 2).trans ?_,h₁,?_⟩
  · rw [← rpow_two,← rpow_mul hL₀.le]
    exact rpow_le_rpow_of_exponent_le hL (by linarith [P.upper])
  · rw [test,← mul_assoc,mul_rpow (by positivity) hu₀.le,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₂ : 2*L^P.d ≤ L^(P.d+P.d) := by
      rw [rpow_add hL₀]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    apply le_trans (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (by positivity) h₂ hp.le) 2)
    rw [← rpow_mul hL₀.le,← rpow_two,← rpow_mul hL₀.le]
    exact rpow_le_rpow_of_exponent_le hL (by linarith [P.unit])

structure Exceptional (L m K J r : ℝ) : Prop where
  small : 3*exp (-m) ≤ 1/2
  chance : ∀ n : ℕ, (n:ℝ) ≤ L →
    32*n*(n*(37+K)*(L^4)^r*exp (-(2*m))) ≤ exp (-m)
  moment : 3*J*80^2*L^4*exp (-m) ≤ 1

theorem Powers.exceptional (P : Powers q p₀ δ) (hK : 1 ≤ K) (hJ : 1 ≤ J) (r : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ u : ℝ, 1 ≤ u → Exceptional L (P.test L u) K J r := by
  filter_upwards [eventually_ge_atTop 1,exponential_beats P.slack 6 0,
    exponential_beats P.slack (32*(37+K)) (2+4*r),
    exponential_beats P.slack (3*J*80^2) 4] with L hL h₁ h₂ h₃ u hu
  have hL₀ := zero_lt_one.trans_le hL
  have he : exp (-P.test L u) ≤ exp (-(L^P.d)) :=
    exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right (by positivity) hu))
  rw [rpow_zero] at h₁
  rw [show (4:ℝ)=↑(4:ℕ) by norm_num,rpow_natCast] at h₃
  refine ⟨by linarith only [he,h₁],?_,(mul_le_mul_of_nonneg_left he
    (by have := zero_lt_one.trans_le hJ;positivity)).trans h₃⟩
  intro n hn
  have hK' := zero_lt_one.trans_le hK
  have hh : 32*n*(n*(37+K)*(L^4)^r)*exp (-P.test L u) ≤ 1 := by
    rw [rpow_add hL₀,rpow_two,rpow_mul hL₀.le,show (4:ℝ)=↑(4:ℕ) by norm_num,rpow_natCast] at h₂
    refine (mul_le_mul ?_ he (exp_pos _).le (by positivity)).trans h₂
    rw [show 32*(37+K)*(L^2*(L^4)^r) = 32*L*(L*(37+K)*(L^4)^r) by ring]
    gcongr
  rw [show -(2*P.test L u) = -P.test L u + -P.test L u by ring,exp_add,← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le hh

end
end KPZ.Centered
