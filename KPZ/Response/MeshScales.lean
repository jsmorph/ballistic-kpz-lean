module

public import KPZ.Response.PowerRadius
public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {η b δ W : ℝ} {k m : ℕ}

theorem width_power (hg : BetaGrowth) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^σ ≤ spatialWidth n := by
  obtain ⟨c,θ,hc,hθ,h⟩ := hg
  refine ⟨θ/2,half_pos hθ,?_⟩
  filter_upwards [smaller_power (half_lt_self hθ) (speed/c),eventually_ge_atTop 1] with n hn hn'
  have ht : 1 ≤ (n:ℝ≥0) := by exact_mod_cast hn'
  have he := h 1 n le_rfl ht
  rw [NNReal.coe_one,NNReal.coe_natCast,div_one] at he
  apply le_trans _ (spatialWidth_lower ht)
  rw [le_div_iff₀ speed_pos,mul_comm]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc,mul_comm _ c] at hn
  exact hn.le.trans (he.trans (div_le_self (beta_pos n).le (beta_one_le 1)))

private theorem small_mesh_power (hη : 0 < η) (p : ℕ) (h : η*p < δ) :
    ∀ᶠ n : ℕ in atTop, (⌈(n:ℝ)^η⌉₊ : ℝ)^p ≤ (n:ℝ)^δ := by
  filter_upwards [smaller_power h (2^p),eventually_ge_atTop 1] with n hn ht
  have he : 1 ≤ (n:ℝ)^η := one_le_rpow (by exact_mod_cast ht) hη.le
  rw [Real.rpow_mul_natCast (by positivity),← mul_pow] at hn
  exact (pow_le_pow_left₀ (by positivity) (by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans he)] :
    (⌈(n:ℝ)^η⌉₊:ℝ) ≤ 2*(n:ℝ)^η) p).trans hn.le

theorem price_exponents (hg : BetaGrowth) (hb : 0 < b) (hδ : 0 < δ) (q : ℕ) :
    ∃ (η : ℝ) (r : ℕ), 0 < η ∧ 3 ≤ r ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
      1 ≤ (k:ℝ) ∧ (n:ℝ)^η ≤ k ∧ 2*k ≤ (n:ℝ)^b ∧
      ((k:ℝ)^q)^2 * k^20 ≤ spatialWidth n ∧
      ((k:ℝ)^q)^2 * k^48 ≤ (n:ℝ)^δ ∧
      ((window 0 ⌊(n:ℝ)^η * spatialWidth n⌋₊).card:ℝ) ≤ (k:ℝ)^r := by
  obtain ⟨σ,hσ,hw⟩ := width_power hg
  let p := 2*q+48
  let η := min (min b 1) (min σ δ / p) / 2
  have hp : (0:ℝ) < p := by unfold p; positivity
  have he : 0 < η := by unfold η; positivity
  have h₁ := half_lt_self (by positivity : 0 < min (min b 1) (min σ δ / p))
  have h₂ : η < b := lt_of_lt_of_le h₁ ((min_le_left _ _).trans (min_le_left _ _))
  have h₃ : η ≤ 1 := le_trans h₁.le ((min_le_left _ _).trans (min_le_right _ _))
  have h₄ : η*p < min σ δ := (lt_div_iff₀ hp).mp (h₁.trans_le (min_le_right _ _))
  obtain ⟨r,hr⟩ := exists_nat_ge (3/η)
  let r' := r+3
  have hr' : 2 < η*r' := by
    have hu := (div_le_iff₀ he).mp hr
    unfold r'
    push_cast
    linarith
  refine ⟨η,r',he,by unfold r'; omega,?_⟩
  filter_upwards [eventually_ge_atTop 1,hw,small_mesh_power he p (h₄.trans_le (min_le_left _ _)),
    small_mesh_power he p (h₄.trans_le (min_le_right _ _)),smaller_power h₂ 4,
    powerRadius_card he h₃,smaller_power hr' 5] with n hn hn' h₅ h₆ h₇ h₈ h₉
  let k := ⌈(n:ℝ)^η⌉₊
  have hn₁ := one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) he.le
  have hk : 1 ≤ (k:ℝ) := hn₁.trans (Nat.le_ceil _)
  have hp' : (k:ℝ)^p = ((k:ℝ)^q)^2 * k^48 := by unfold p; rw [pow_add,mul_comm 2,pow_mul]
  refine ⟨k,hk,Nat.le_ceil _,?_,?_,hp'.ge.trans h₆,?_⟩
  · unfold k
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hn₁)]
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by norm_num : 20 ≤ 48))
      (sq_nonneg _)).trans (hp'.ge.trans (h₅.trans hn'))
  · have hs : window 0 ⌊(n:ℝ)^η * spatialWidth n⌋₊ ⊆ window 0 (powerRadius η n) :=
      fun i hi => mem_window.mpr ((mem_window.mp hi).trans (Nat.floor_le_ceil _))
    apply (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    apply h₈.trans
    rw [Real.rpow_mul_natCast (by positivity),Real.rpow_two] at h₉
    exact h₉.le.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)

theorem mesh_step (hk : 1 ≤ (k:ℝ)) (hm : 0 < m)
    (hW : (m:ℝ)^2*k^20 ≤ W) :
    ∃ ℓ : ℕ, m ≤ ℓ ∧ (ℓ:ℝ) ≤ 2*W/(m*k^20) ∧
      k*W ≤ ((k^21*(m*ℓ):ℕ):ℝ) ∧ ((k^21*(m*ℓ):ℕ):ℝ) ≤ 2*k*W := by
  have hk' := zero_lt_one.trans_le hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let x := W / (m*(k:ℝ)^20)
  have h₁ : m ≤ x := by
    rw [le_div_iff₀ (by positivity)]
    exact (by ring : (m:ℝ)*(m*k^20) = (m:ℝ)^2*k^20).le.trans hW
  have h₂ : 1 ≤ x := hm'.trans h₁
  let ℓ := ⌈x⌉₊
  have h₃ : (ℓ:ℝ) ≤ 2*W/(m*k^20) := by
    rw [mul_div_assoc]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans h₂)).le.trans (by
      change x+1 ≤ 2*x
      linarith)
  refine ⟨ℓ,(Nat.cast_le (α := ℝ)).mp (h₁.trans (Nat.le_ceil _)),h₃,?_⟩
  push_cast
  constructor
  · exact le_trans (b := (k:ℝ)^21*(m*x)) (by unfold x; field_simp; exact le_rfl)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
        (by positivity))
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity))
      (by positivity)).trans_eq (by field_simp)

end Response

end
end KPZ
