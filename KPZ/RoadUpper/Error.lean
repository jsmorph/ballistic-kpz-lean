module

public import KPZ.RoadUpper.Coupling
public import KPZ.RoadUpper.Model
public import KPZ.Fields.PriceMesh

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

variable {Λ J : ℕ} {δ : ℝ}

theorem multiple_error (hn : 1 ≤ n) (hn' : n ≤ Λ) (hR : R ≤ n^2) :
    n*(2*R+1:ℝ)^2/(Λ:ℝ)^10 ≤ 9/(Λ:ℝ)^3 := by
  have h₀ : 1 ≤ (Λ:ℝ) := by exact_mod_cast hn.trans hn'
  have h₁ : (n:ℝ) ≤ Λ := by exact_mod_cast hn'
  have h₂ : (R:ℝ) ≤ (Λ:ℝ)^2 := by exact_mod_cast hR.trans (Nat.pow_le_pow_left hn' _)
  have h₃ : 2*(R:ℝ)+1 ≤ 3*(Λ:ℝ)^2 := by linarith only [h₂,one_le_pow₀ h₀ (n := 2)]
  have he := mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₃ 2)
    (by positivity) (by positivity)
  have hΛ := hn.trans hn'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ := pow_le_pow_right₀ h₀ (show 8 ≤ 10 by norm_num)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (Λ:ℝ)^3 by positivity),h₄]

theorem transfer_error (hq : q < 1) : ∀ᶠ n : ℕ in atTop, ∀ Λ R : ℕ,
    n ≤ Λ → Λ ≤ n^100 → R ≤ n^2 → error Λ n R q*((speed+Λ)*n) ≤ 1 := by
  have hv := speed_pos
  filter_upwards [polynomial_decay zero_lt_one (reachRate_pos hq) 1 0 300,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (10*(speed+1)),
    eventually_ge_atTop 1] with n hn hn' hn₀ Λ R h₁ h₂ hR
  have hΛ : 1 ≤ Λ := hn₀.trans h₁
  have hΛ' : 1 ≤ (Λ:ℝ) := by exact_mod_cast hΛ
  have he : error Λ n R q ≤ 10/(Λ:ℝ)^3 := by
    rw [error,show (10:ℝ) = 9+1 by norm_num,add_div]
    apply add_le_add (multiple_error hn₀ h₁ hR)
    simp only [pow_zero,one_mul,rpow_one] at hn
    apply hn.trans
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show Λ^3 ≤ n^300 by
        rw [show 300 = 100*3 by decide,pow_mul]
        exact Nat.pow_le_pow_left h₂ _))
  have hh : (speed+Λ)*n ≤ (speed+1)*(Λ:ℝ)^2 := by
    rw [sq,← mul_assoc]
    apply mul_le_mul _ (Nat.cast_le.mpr h₁) (by positivity) (by positivity)
    linarith only [le_mul_of_one_le_right hv.le hΛ']
  refine (mul_le_mul he hh (by positivity) (by positivity)).trans ?_
  have ht := hn'.trans (Nat.cast_le.mpr h₁)
  field_simp
  linarith only [ht]

theorem penalty_range {J : ℕ} (hi : J ≤ i) (hj : i ≤ j) (hj' : j ≤ i+i)
    (hn : duration j ≤ n) (hn' : n ≤ duration (j+J)) :
    n ≤ penalty i ∧ penalty i ≤ n^100 := by
  rw [penalty,← pow_mul]
  constructor
  · exact hn'.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [mul_comm 100, pow_mul]
  exact Nat.pow_le_pow_left ((pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) hj).trans hn) _

theorem speed_accuracy (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, Penalty.v (penalty i) ≤ speed+δ*(1/4:ℝ)^i := by
  obtain ⟨C,hC,h⟩ := Penalty.shape_comparison (by norm_num : (0:ℝ) < 1)
  have hh := (Separation.diagonal_error (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : 1 < (2:ℕ)^100) (by norm_num)).const_mul C
  rw [mul_zero] at hh
  filter_upwards [penalty_limit.eventually h,hh.eventually_le_const hδ] with i hi hl
  have he := (abs_le.mp (hi 0 (by norm_num))).2
  rw [profile_zero] at he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hl
  exact sub_le_iff_le_add'.mp (he.trans hl)

end
end KPZ.RoadUpper
