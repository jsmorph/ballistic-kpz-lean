module

public import KPZ.Centered.Layout

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {δ L Z K J r A W p q u m : ℝ} {t s : ℝ≥0} {x : ℤ} {n : ℕ}

theorem Split.budget (h : Split δ L Z t x n s) (hm : Thresholds q p Z u m)
    (hZ : (2*K*80)^2 ≤ Z) (hW : W*Z = unitCost t x) (A : ℝ) :
    (2*(K*(A*(2*m)^p)))^2 * beta s * (Z^2*(B t x+beta t)) ≤
      (A*u^p*W/(80*m))^2 := by
  have hz := zero_lt_one.trans_le h.gain
  have hb := beta_pos s
  have hc := beta_pos t
  have hk := B_nonneg t x
  have hp := zero_lt_one.trans_le (hm.lower.trans hm.increase)
  have hg : (2*K*80)^2*m^2*((2*m)^p)^2*Z^4*beta s ≤ (u^p)^2*beta t := by
    calc
      _ ≤ Z*Z*(Z*(u^p)^2)*Z^4*beta s := by
        have h₁ := hm.square
        have h₂ := hm.power
        gcongr
      _ = (u^p)^2*(Z^7*beta s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.gain (by norm_num : (7:ℕ) ≤ 8)) hb.le).trans h.growth) (sq_nonneg _)
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hz 2)
  calc
    _ = ((2*K*80)^2*m^2*((2*m)^p)^2*Z^4*beta s)*(A^2*(B t x+beta t)) := by ring
    _ ≤ (u^p)^2*beta t*(A^2*(B t x+beta t)) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (A*u^p)^2*(beta t*(B t x+beta t)) := by ring
    _ = _ := by rw [← unit_sq,← hW]; ring

theorem Split.moment (h : Split δ L Z t x n s) (hm : Thresholds q p Z u m)
    (he : Exceptional L m K J r) (hJ : 1 ≤ J) (hA : 1 ≤ A) (hp : 1 ≤ p)
    (hW : beta t ≤ W) (h₂ : (∫ ξ, Q0 t 0 x ξ ^ 2 ∂clocks t) ≤ J*(B t x+beta t)^2) :
    3*exp (-m)*(∫ ξ, Q0 t 0 x ξ ^ 2 ∂clocks t) ≤ (A*u^p*W/(80*m))^2 := by
  have hb := beta_pos t
  have hL : 1 ≤ L := by linarith [h.large]
  have hJ' := zero_lt_one.trans_le hJ
  have hm' := zero_lt_one.trans_le (hm.lower.trans hm.increase)
  have h₁ : beta t ≤ A*u^p*W := hW.trans (le_mul_of_one_le_left (hb.le.trans hW)
    (one_le_mul_of_one_le_of_one_le hA (one_le_rpow hm.lower (zero_le_one.trans hp))))
  have h₃ : m ≤ L := by
    have hz := (le_self_pow₀ h.gain (by norm_num : (2:ℕ) ≠ 0)).trans h.tube
    linarith only [hm.upper,hm',hz]
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 3*exp (-m)*(J*(B t x+beta t)^2)*(80*L)^2 := by
      gcongr
    _ = 3*J*80^2*L^4*exp (-m)*(beta t)^2 := by rw [← level_mul,← h.price];ring
    _ ≤ (beta t)^2 := mul_le_of_le_one_left (sq_nonneg _) he.moment
    _ ≤ _ := pow_le_pow_left₀ hb.le h₁ 2

end
end KPZ.Centered
