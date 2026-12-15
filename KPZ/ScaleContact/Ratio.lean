module

public import KPZ.Response.Unfavorable.Interpolated
public import KPZ.Gain.Theorem

@[expose] public section

namespace KPZ.Fields.Contact

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

theorem amplitude_ratio {α : ℝ} (ha : α ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i j : ℕ, i ≤ j →
      amplitude α j ≤ C*((2:ℝ)^j/2^i)^(1/2:ℝ)*amplitude α i := by
  obtain ⟨K,d,hK,hd,hb⟩ := beta_upper_growth
  let C := max 1 K
  have hC : 1 ≤ C := le_max_left _ _
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro i j hij
  have hai := amplitude_pos α i
  induction j,hij using Nat.le_induction with
  | base =>
    rw [div_self (by positivity),one_rpow,mul_one]
    exact le_mul_of_one_le_left hai.le hC
  | succ j hij ih =>
    rw [amplitude]
    apply max_le
    · calc
        _ ≤ (2:ℝ)^(1/2:ℝ)*(C*((2:ℝ)^j/2^i)^(1/2:ℝ)*amplitude α i) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num) ha) ih
            (amplitude_pos _ _).le (by positivity)
        _ = _ := by
          rw [pow_succ',mul_div_assoc,mul_rpow (by norm_num) (by positivity)]
          ring
    have he : 1 ≤ (2:ℝ)^ (j+1)/2^i :=
      (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (Nat.le_succ_of_le hij))
    have hg := hb (2^i) (2^(j+1)) (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ_of_le hij))
    simp only [NNReal.coe_pow,NNReal.coe_ofNat] at hg
    apply ((div_le_iff₀ (beta_pos _)).mp hg).trans
    exact mul_le_mul (mul_le_mul (le_max_right _ _)
      (rpow_le_rpow_of_exponent_le he (by linarith)) (by positivity) hC'.le)
      (beta_le_amplitude _ _) (beta_pos _).le (by positivity)

theorem realScale_ratio {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t →
      realScale α t / realScale α s ≤ C*((t:ℝ)/s)^(1/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := amplitude_ratio ha'
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C*4,by positivity,?_⟩
  intro s t hs hst
  obtain ⟨hl,hu,ha₁,_⟩ := bracket_scale ha hs
  obtain ⟨hl',_,_,ha₂⟩ := bracket_scale ha (hs.trans hst)
  let i := Nat.log 2 ⌊(s:ℝ)⌋₊
  let j := Nat.log 2 ⌊(t:ℝ)⌋₊
  have hij : i ≤ j := Nat.log_mono_right (Nat.floor_mono (NNReal.coe_le_coe.mpr hst))
  have hs₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have hh : (2:ℝ)^(j+1)/2^i ≤ 4*((t:ℝ)/s) := by
    have hl₀ : (2:ℝ)^j ≤ t := by exact_mod_cast hl'
    have hu₀ : (s:ℝ) ≤ 2^(i+1) := by exact_mod_cast hu
    rw [pow_succ] at hu₀ ⊢
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hs₀]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hl₀ (by norm_num : (0:ℝ) ≤ 2))
      hu₀ s.coe_nonneg (by positivity)).trans_eq
    ring
  have hh' := rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/2)
  rw [mul_rpow (by norm_num) (by positivity)] at hh'
  have h₄ : (4:ℝ)^(1/2:ℝ) ≤ 4 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  apply (div_le_iff₀ (realScale_pos _ _)).mpr
  apply (ha₂.trans (h i _ (Nat.le_succ_of_le hij))).trans
  rw [mul_assoc C 4]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (hh'.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))) hC'.le)
    ha₁ (amplitude_pos _ _).le (by positivity)

end
end KPZ.Fields.Contact
