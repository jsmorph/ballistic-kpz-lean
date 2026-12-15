module

public import KPZ.Centered.Powers

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real
variable {q p₀ δ L Z : ℝ} {t s : ℝ≥0} {x : ℤ} {n : ℕ}

structure Split (δ L Z : ℝ) (t : ℝ≥0) (x : ℤ) (n : ℕ) (s : ℝ≥0) : Prop where
  price : L = level t x
  large : 2 ≤ L
  gain : 1 ≤ Z
  tube : Z^2 ≤ L
  number : 2 ≤ n
  count : (n:ℝ) ≤ L
  partition : t = n*s
  duration : (t:ℝ)^(1/2:ℝ) ≤ s
  full : 1 ≤ s
  small : Z^2*(B t x+beta t) < speed*s
  growth : Z^8*beta s ≤ beta t
  limit : Z ≤ (s:ℝ)^δ
  reach : Z ≤ (t:ℝ)^(1/2:ℝ)

theorem Split.le (h : Split δ L Z t x n s) : s ≤ t := by
  rw [h.partition]
  exact le_mul_of_one_le_left (zero_le_one.trans h.full) (by exact_mod_cast (show 1 ≤ n by have := h.number;omega))

theorem Powers.reduce (P : Powers q p₀ δ) (hL : 2 ≤ L) (ht : L ≤ (t:ℝ))
    (hb : (t:ℝ)^(8*P.a) ≤ beta t) (hu : unitCost t x < (t:ℝ)^(1/2+2*P.a))
    (hn₀ : 2 ≤ n) (hn : (n:ℝ) ≤ L^(2*P.a)) (he : t = n*s) :
    P.gain L^2 * (B t x+beta t) < speed*s := by
  have hL₁ : 1 ≤ L := by linarith
  have ht₁ := hL₁.trans ht
  have ht' := zero_lt_one.trans_le ht₁
  have ha := P.pos
  have hm := pow_lt_pow_left₀ hu (unit_pos _ _).le (by norm_num : (2:ℕ) ≠ 0)
  rw [unit_sq,← rpow_two,← rpow_mul ht'.le] at hm
  have hn' : n*(P.gain L^2) * ((t:ℝ)^((1/2+2*P.a)*2)) ≤ (t:ℝ)^(8*P.a) * t := by
    have he₁ := (mul_le_mul hn (P.gain_pow hL₁) (sq_nonneg _) (by positivity)).trans
      (mul_le_mul (rpow_le_rpow (by linarith) ht (by positivity : 0 ≤ 2*P.a))
        (rpow_le_rpow (by linarith) ht ha.le) (by positivity) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_right he₁ (by positivity))
    rw [← rpow_add ht', ← rpow_add ht', ← rpow_add_one ht'.ne']
    exact rpow_le_rpow_of_exponent_le ht₁ (by linarith)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hg := zero_lt_one.trans_le (P.gain_one hL₁)
  have h₁ := (mul_lt_mul_of_pos_left hm (mul_pos hn₀ (pow_pos hg 2))).trans_le
    (hn'.trans (mul_le_mul_of_nonneg_right hb ht'.le))
  have h₂ : n*(P.gain L^2*(B t x+beta t)) < (t:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (beta_pos t).le
    linarith only [h₁]
  have h₃ : (t:ℝ) = n*(s:ℝ) := by rw [he,NNReal.coe_mul,NNReal.coe_natCast]
  exact (lt_of_mul_lt_mul_left (h₂.trans_eq h₃) hn₀.le).trans_le
    (le_mul_of_one_le_left s.coe_nonneg speed_lower)


theorem Powers.split (P : Powers q p₀ δ) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℝ≥0, L ≤ (t:ℝ) → (t:ℝ)^(8*P.a) ≤ beta t →
      ∀ x : ℤ, L = level t x → unitCost t x < (t:ℝ)^(1/2+2*P.a) →
        ∃ n s, Split δ L (P.gain L) t x n s := by
  filter_upwards [P.count_bounds,P.count_growth,eventually_ge_atTop 2]
    with L hn hg hL t ht hb x hx hu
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
  refine ⟨n,s,hx,hL,P.gain_one hL₁,(P.gain_pow hL₁).trans ?_,hn₀,hn₁,he,hs,hs₀,
    P.reduce hL ht hb hu hn₀ hn.2 he,hg s t hs₀ he,?_,
    h₂.trans (rpow_le_rpow_of_exponent_le ht₁ (by linarith [P.small]))⟩
  · exact rpow_le_self_of_one_le hL₁ (by linarith [P.small])
  · refine h₂.trans (le_trans ?_ (rpow_le_rpow (by positivity) hs (ha.le.trans P.delta)))
    rw [← rpow_mul ht'.le]
    exact rpow_le_rpow_of_exponent_le ht₁ (by linarith [P.delta])

end
end KPZ.Centered
