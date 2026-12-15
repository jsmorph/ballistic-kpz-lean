module

public import KPZ.EnvelopeMarks.Growth

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

theorem reduce (P : Powers q p δ) (hξ : 1/4+20*P.a ≤ ξ) (hξ' : ξ ≤ 1/2)
    (hL : 2 ≤ L) (ht : L ≤ (t:ℝ)) (hx : L = level t x)
    (hb : (t:ℝ)^(1/3-P.a) ≤ beta t ∧ beta t ≤ (t:ℝ)^(1/3+P.a))
    (hu : strongCost t ξ x < (t:ℝ)^(1/2+P.a))
    (hn₀ : 2 ≤ n) (hn : (n:ℝ) ≤ L^(2*P.a)) (he : t = n*s) :
    P.gain L^2 * (B t x+beta t) < speed*s := by
  have hL₁ : 1 ≤ L := by linarith
  have ht₁ := hL₁.trans ht
  have ht' := zero_lt_one.trans_le ht₁
  have ha := P.pos
  have hξ₀ : 0 < ξ := by linarith
  have hm : L < (t:ℝ)^(2/3-5*P.a) := by
    rw [strong_eq,←hx] at hu
    apply (rpow_lt_rpow_iff (zero_le_one.trans hL₁) (by positivity) hξ₀).mp
    rw [← rpow_mul ht'.le]
    apply lt_of_mul_lt_mul_left _ (beta_pos t).le
    refine hu.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right hb.1 (by positivity)))
    rw [← rpow_add ht']
    exact rpow_le_rpow_of_exponent_le ht₁ (by nlinarith)
  have hn' : n*(P.gain L^2) ≤ (t:ℝ)^(3*P.a) := by
    have he₁ := (mul_le_mul hn (P.gain_pow hL₁) (sq_nonneg _) (by positivity)).trans
      (mul_le_mul (rpow_le_rpow (by linarith) ht (by positivity : 0 ≤ 2*P.a))
        (rpow_le_rpow (by linarith) ht ha.le) (by positivity) (by positivity))
    rw [← rpow_add ht',show 2*P.a+P.a = 3*P.a by ring] at he₁
    exact he₁
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h₂ : n*(P.gain L^2*(B t x+beta t)) < (t:ℝ) := by
    rw [←level_mul,←hx,←mul_assoc]
    have hh := mul_lt_mul_of_pos_right hm (beta_pos t)
    refine (mul_lt_mul_of_pos_left hh
      (mul_pos hn₀ (pow_pos (zero_lt_one.trans_le (P.gain_one hL₁)) 2))).trans_le ?_
    refine le_trans (mul_le_mul hn' (mul_le_mul_of_nonneg_left hb.2 (by positivity))
      (mul_nonneg (by positivity) (beta_pos t).le) (by positivity)) ?_
    rw [← rpow_add ht', ← rpow_add ht']
    exact rpow_le_self_of_one_le ht₁ (by linarith)
  have h₃ : (t:ℝ) = n*(s:ℝ) := by rw [he,NNReal.coe_mul,NNReal.coe_natCast]
  exact (lt_of_mul_lt_mul_left (h₂.trans_eq h₃) hn₀.le).trans_le
    (le_mul_of_one_le_left s.coe_nonneg speed_lower)

theorem split (P : Powers q p δ) (hξ : 1/4+20*P.a ≤ ξ) (hξ' : ξ ≤ 1/2) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ≥0, L ≤ (t:ℝ) → ((t:ℝ)^(1/3-P.a) ≤ beta t ∧ beta t ≤ (t:ℝ)^(1/3+P.a)) →
      ∀ x : ℤ, L = level t x → strongCost t ξ x < (t:ℝ)^(1/2+P.a) →
        ∃ n s, Split δ L (P.gain L) t x n s ∧ n = P.count L ∧
          (n:ℝ)^(1/3-P.a)*beta s ≤ beta t := by
  filter_upwards [P.count_bounds,P.count_growth,P.count_atTop.eventually (gain_beta P.pos),
    eventually_ge_atTop 2]
    with L hn hg hβ hL t ht hb x hx hu
  let n := P.count L
  let s := t/n
  have hn₀ : 2 ≤ n := hn.1
  have hn' : (0:ℝ≥0) < n := Nat.cast_pos.mpr (by omega)
  have he : t = n*s := (mul_div_cancel₀ _ hn'.ne').symm
  have hL₁ : 1 ≤ L := by linarith
  have ht₁ := hL₁.trans ht
  have ht' := zero_lt_one.trans_le ht₁
  have ha := P.pos
  have hn₁ : (n:ℝ) ≤ L := hn.2.trans (rpow_le_self_of_one_le hL₁ (by linarith [P.small]))
  have hn₂ : (n:ℝ) ≤ (t:ℝ)^(1/2:ℝ) := hn.2.trans
    ((rpow_le_rpow (zero_le_one.trans hL₁) ht (by positivity)).trans
      (rpow_le_rpow_of_exponent_le ht₁ (by linarith [P.small])))
  have hs : (t:ℝ)^(1/2:ℝ) ≤ s := by
    apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hn')
    rw [← NNReal.coe_mul,← he]
    exact (mul_le_mul_of_nonneg_right hn₂ (by positivity)).trans_eq
      (by rw [← rpow_add ht',add_halves,rpow_one])
  have hs₁ := (one_le_rpow ht₁ (by norm_num : (0:ℝ) ≤ 1/2)).trans hs
  have hs₀ : 1 ≤ s := by exact_mod_cast hs₁
  have h₁ : P.a^2/8 ≤ P.a/2 := by nlinarith [P.small]
  have h₂ : P.gain L ≤ (t:ℝ)^(P.a^2/8) :=
    rpow_le_rpow (zero_le_one.trans hL₁) ht (by positivity)
  refine ⟨n,s,⟨hx,hL,P.gain_one hL₁,(P.gain_pow hL₁).trans ?_,hn₀,hn₁,he,hs,hs₀,
    reduce P hξ hξ' hL ht hx hb hu hn₀ hn.2 he,hg s t hs₀ he,?_,
    h₂.trans (rpow_le_rpow_of_exponent_le ht₁ (by linarith [P.small]))⟩,rfl,hβ s t hs₀ he⟩
  · exact rpow_le_self_of_one_le hL₁ (by linarith [P.small])
  · refine h₂.trans (le_trans ?_ (rpow_le_rpow (by positivity) hs (ha.le.trans P.delta)))
    rw [← rpow_mul ht'.le]
    exact rpow_le_rpow_of_exponent_le ht₁ (by linarith [P.delta])

end
end KPZ.EnvelopeMarks
