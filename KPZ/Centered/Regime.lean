module

public import KPZ.Centered.Doubling
public import KPZ.Fields.Dyadic

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks.Dyad Real

structure Regime where
  α : ℝ
  A : Setup α
  K : ℝ
  hK : 1 ≤ K
  envelope : ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K * beta (2^i)
  contraction : AngularContraction

theorem dyadic_time (L : ℕ) :
    ∀ᶠ t : ℝ≥0 in atTop, ∃ i : ℕ, L ≤ i ∧ (2:ℝ)^i ≤ t ∧ (t:ℝ) ≤ 2*2^i := by
  filter_upwards [eventually_ge_atTop ((2:ℝ≥0)^L)] with t ht
  have h₀ : (2:ℝ)^L ≤ t := by exact_mod_cast ht
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans h₀) (by norm_num : (1:ℝ)<2)
  have hh := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (h₀.trans_lt hi')
  exact ⟨i,by omega,hi,by rw [pow_succ'] at hi'; exact hi'.le⟩

namespace Regime

variable (R : Regime)

theorem angle_comparison :
    ∀ᶠ i : ℕ in atTop, angle R.α i ≤ R.K * angularWidth (2^i) := by
  filter_upwards [R.envelope] with i hi
  let b := beta ((2:ℝ≥0)^i) / (2:ℝ)^i
  have hp : 0 < b := div_pos (beta_pos _) (by positivity)
  have hq := price_pos R.α i
  have hb : b ≤ price R.α i :=
    div_le_div_of_nonneg_right (beta_le_amplitude _ _) (by positivity)
  have he : price R.α i ≤ R.K * b := by
    unfold price b
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi (by positivity)
  have h := (div_le_div_iff₀ hq hp).mp (width_ratio hp hb)
  unfold angle angularWidth
  push_cast
  apply le_of_mul_le_mul_right _ hp
  change width (price R.α i) * b ≤ R.K * width b * b
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_right he (width_pos hp).le]

theorem angle_drop {C : ℝ} (hC : 0 < C) :
    ∃ J : ℕ, ∀ᶠ i : ℕ in atTop, C * angle R.α (i+J) ≤ angle R.α i := by
  obtain ⟨r,hr,hr',he⟩ := R.contraction.geometric
  have hk : 0 < R.K := zero_lt_one.trans_le R.hK
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(2*C*R.K)) hr'
  rw [lt_div_iff₀ (by positivity)] at hJ
  have hd := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0)<2)).eventually he
  refine ⟨J,?_⟩
  filter_upwards [hd,(tendsto_add_atTop_nat J).eventually R.angle_comparison] with i hi h
  have he' := (hi J).1
  rw [dyadic,mul_comm,← pow_add] at he'
  apply (mul_le_mul_of_nonneg_left h hC.le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hk.le) hC.le).trans
  apply le_trans _ (angular_le R.α i)
  linarith only [mul_le_mul_of_nonneg_right hJ.le
    (angularWidth_pos (by positivity : 0 < (2:ℝ≥0)^i)).le]

theorem price_comparison (j m : ℕ) :
    price R.α j ≤ 2^m * price R.α (j+m) := by
  have hh := amplitude_mono R.A.alpha.le (Nat.le_add_right j m)
  unfold price
  rw [pow_add]
  field_simp
  exact hh

theorem top_price {i : ℕ} {t : ℝ≥0} (he : amplitude R.α i ≤ R.K * beta (2^i))
    (ht : (2:ℝ)^i ≤ t) (ht' : (t:ℝ) ≤ 2*2^i) :
    (t:ℝ) * price R.α i ≤ 2*R.K*beta t := by
  have hb := beta_mono (by positivity : 0 < (2:ℝ≥0)^i) (show (2:ℝ≥0)^i ≤ t by exact_mod_cast ht)
  apply (mul_le_mul_of_nonneg_right ht' (price_pos _ _).le).trans
  rw [mul_assoc,price,mul_div_cancel₀ _ (by positivity : (2:ℝ)^i ≠ 0),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans R.hK))) zero_le_two

end Regime

end
end KPZ.Centered
