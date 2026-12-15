module

public import KPZ.EnvelopeMarks.Times

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

variable {Z K A m : ℝ}

private theorem scale_saving (ha : 0 < a) (hξ : 1/4+20*a ≤ ξ) (hξ' : ξ ≤ 1/2)
    (hn : 1 ≤ (n:ℝ)) (hh : (n:ℝ)^(1/3-a)*beta s ≤ beta t) :
    (n:ℝ)^a * (n * beta s^2 / (n * beta s)^(2*ξ)) ≤ beta t^(2-2*ξ) := by
  have hs := beta_pos s
  have hn' := zero_lt_one.trans_le hn
  refine le_trans ?_ (rpow_le_rpow (by positivity) hh (by linarith : 0 ≤ 2-2*ξ))
  rw [mul_rpow (by positivity : 0 ≤ (n:ℝ)^(1/3-a)) hs.le,← rpow_mul hn'.le]
  have h₁ : a+(1-2*ξ) ≤ (1/3-a)*(2-2*ξ) := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn h₁) (by positivity))
  rw [rpow_add hn', rpow_sub hn', rpow_sub hs, mul_rpow hn'.le hs.le, rpow_two, rpow_one]
  exact le_of_eq (by ring)

private theorem saving (P : Powers q p δ) (hξ : 1/4+20*P.a ≤ ξ) (hξ' : ξ ≤ 1/2)
    (h : Split δ L (P.gain L) t x n s) (he : n = P.count L)
    (hh : (n:ℝ)^(1/3-P.a)*beta s ≤ beta t) :
    (P.gain L)^6 * allowance n s (P.gain L^2*(B t x+beta t)) ξ ≤
      (strongCost t ξ x)^2 := by
  let Z := P.gain L
  have hZ : 1 ≤ Z := h.gain
  have hL : 1 ≤ L := by linarith [h.large]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := h.number;omega)
  have ha := P.pos
  have hs := beta_pos s
  have ht := beta_pos t
  have hz := zero_lt_one.trans_le hZ
  have h₀ := zero_lt_one.trans_le hL
  have h₁ : Z^8 ≤ (n:ℝ)^P.a := by
    rw [he]
    refine le_trans ?_ (rpow_le_rpow (by positivity : 0 ≤ L^P.a) (Nat.le_ceil _) ha.le)
    unfold Z Powers.gain
    rw [← rpow_natCast,← rpow_mul h₀.le,← rpow_mul h₀.le]
    exact le_of_eq (by norm_num;ring_nf)
  have h₂ : (Z^2)^(2*ξ) ≤ Z^2 :=
    rpow_le_self_of_one_le (one_le_pow₀ hZ) (by linarith)
  rw [strong_eq,←h.price,allowance,←level_mul,←h.price]
  change Z^6 * (n * beta s^2 * (Z^2*(L*beta t)/(n*beta s))^(2*ξ)) ≤ _
  rw [div_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
    mul_rpow h₀.le ht.le]
  calc
    _ = Z^6 * (Z^2)^(2*ξ) * (n * beta s^2 / (n * beta s)^(2*ξ)) *
        (L^(2*ξ) * beta t^(2*ξ)) := by ring
    _ ≤ Z^6 * Z^2 * (n * beta s^2 / (n * beta s)^(2*ξ)) *
        (L^(2*ξ) * beta t^(2*ξ)) := by gcongr
    _ ≤ beta t^(2-2*ξ) * (L^(2*ξ) * beta t^(2*ξ)) := by
      rw [←pow_add]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
        (scale_saving ha hξ hξ' hn hh)) (by positivity)
    _ = _ := by
      rw [rpow_sub ht,rpow_two,mul_comm (2:ℝ) ξ,rpow_mul h₀.le,rpow_two]
      field_simp

theorem budget (P : Powers q p δ) (hξ : 1/4+20*P.a ≤ ξ) (hξ' : ξ ≤ 1/2)
    (h : Split δ L (P.gain L) t x n s) (he : n = P.count L)
    (hh : (n:ℝ)^(1/3-P.a)*beta s ≤ beta t)
    (hm : Thresholds q P.p (P.gain L) u m)
    (hZ : 2*(2*K*80)^2 ≤ P.gain L) (A : ℝ) :
    (2*(K*(A*(2*m)^P.p)))^2 * (2*allowance n s (P.gain L^2*(B t x+beta t)) ξ) ≤
      (A*u^P.p*strongCost t ξ x/(80*m))^2 := by
  let Z := P.gain L
  let S := allowance n s (Z^2*(B t x+beta t)) ξ
  have h₁ : 1 ≤ Z := h.gain
  have hz := zero_lt_one.trans_le h₁
  have ht := beta_pos t
  have hb := B_nonneg t x
  have hs : 0 < S := allowance_pos (by have := h.number;omega) (by positivity) _ _
  have hp := zero_lt_one.trans_le (hm.lower.trans hm.increase)
  have hg : 2*(2*K*80)^2*m^2*((2*m)^P.p)^2 ≤ (u^P.p)^2*Z^6 := by
    calc
      _ ≤ Z*Z*(Z*(u^P.p)^2) := by
        have h₂ := hm.square
        have h₃ := hm.power
        exact mul_le_mul (mul_le_mul hZ h₂ (sq_nonneg _) hz.le) h₃ (sq_nonneg _) (by positivity)
      _ = (u^P.p)^2*Z^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by norm_num)) (sq_nonneg _)
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = 2*(2*K*80)^2*m^2*((2*m)^P.p)^2*(A^2*S) := by unfold S Z;ring
    _ ≤ (u^P.p)^2*Z^6*(A^2*S) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (A*u^P.p)^2*(Z^6*S) := by ring
    _ ≤ (A*u^P.p)^2*(strongCost t ξ x)^2 :=
      mul_le_mul_of_nonneg_left (saving P hξ hξ' h he hh) (sq_nonneg _)
    _ = _ := by rw [mul_pow (A*u^P.p)]

end
end KPZ.EnvelopeMarks
