module

public import KPZ.Centered.Split

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {q p₀ δ : ℝ} {t : ℝ≥0} {x : ℤ} {A u : ℝ}

namespace Powers

variable (P : Powers q p₀ δ)

def ξ := 1/2-P.a^2/8

theorem exponent_pos : 0 < P.ξ := by
  rw [ξ]
  nlinarith [P.pos,P.small]

theorem exponent_lt : P.ξ < 1/2 := by
  rw [ξ]
  have := P.pos
  exact sub_lt_self _ (by positivity)

theorem admissible (t : ℝ≥0) : Admissible t (strongCost t P.ξ) :=
  strong_admissible t P.exponent_pos.le (by linarith [P.exponent_lt])

theorem convert (t : ℝ≥0) (x : ℤ) :
    strongCost t P.ξ x * P.gain (level t x) = unitCost t x := by
  have hb := beta_pos t
  have hl := zero_lt_one.trans_le (level_one t x)
  have h : 1+B t x/beta t = level t x := by rw [level,add_div,div_self hb.ne',add_comm]
  rw [strongCost,h,gain,mul_assoc,← rpow_add hl,ξ,sub_add_cancel]
  rw [← sq_eq_sq₀ (by positivity) (unit_pos _ _).le]
  rw [mul_pow,unit_sq,← rpow_two ((level t x)^(1/2:ℝ)),← rpow_mul hl.le,show (1:ℝ)/2*2=1 by ring,rpow_one]
  rw [← level_mul]
  ring

theorem weak (hA : 1 ≤ A) (h : Concentration t A P.p (strongCost t P.ξ)) :
    Concentration t A P.p := by
  intro u hu x hx
  apply le_trans _ (h u hu x hx)
  have he := zero_lt_one.trans_le hA
  have hu₀ := zero_lt_one.trans_le hu
  have hw := le_mul_of_one_le_right ((P.admissible t).pos x).le (P.gain_one (level_one t x))
  rw [P.convert] at hw
  exact measureReal_mono (fun ω hω => lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ A*u^P.p)) hω) (measure_ne_top _ _)

theorem high (hL : level t x ≤ t) (hr : (t:ℝ)^(1/2+2*P.a) ≤ unitCost t x) :
    (t:ℝ)^(1/2+P.a) ≤ strongCost t P.ξ x := by
  have hl := P.gain_one (level_one t x)
  have ht := zero_lt_one.trans_le ((level_one t x).trans hL)
  have h₁ : P.gain (level t x) ≤ (t:ℝ)^P.a :=
    (le_self_pow₀ hl (by norm_num : (2:ℕ) ≠ 0)).trans
      ((P.gain_pow (level_one t x)).trans (rpow_le_rpow
        (zero_le_one.trans (level_one t x)) hL P.pos.le))
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hl)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [P.convert,← rpow_add ht,show 1/2+P.a+P.a=1/2+2*P.a by ring]
  exact hr

end Powers

end
end KPZ.Centered
