module

public import KPZ.Response.Localization

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

def powerRadius (ε : ℝ) (n : ℕ) := ⌈(n:ℝ)^ε * spatialWidth n⌉₊

variable {d ε : ℝ} {n : ℕ}

theorem powerRadius_lower (ε : ℝ) (n : ℕ) :
    (n:ℝ)^ε * spatialWidth n ≤ powerRadius ε n :=
  Nat.le_ceil _

theorem double_beta (hn : 0 < n) : beta (n+n : ℕ) ≤ 2 * beta n := by
  have hp := (by exact_mod_cast hn : 0 < (n : ℝ≥0))
  have hs := (by exact_mod_cast hn : 0 < (n : ℝ))
  have h := beta_ratio hp (show (n : ℝ≥0) ≤ ↑(n+n : ℕ) by exact_mod_cast Nat.le_add_right n n)
  rw [NNReal.coe_natCast,NNReal.coe_natCast,Nat.cast_add (R := ℝ),
    div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le (beta_one_le _))] at h
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem double_width (hn : 0 < n) : spatialWidth (n+n : ℕ) ≤ 2 * spatialWidth n := by
  have hp := (by exact_mod_cast hn : 0 < (n : ℝ≥0))
  have hs := (by exact_mod_cast hn : 0 < (n : ℝ))
  have h := (spatialWidth_ratio hp (show (n : ℝ≥0) ≤ ↑(n+n : ℕ) by
    exact_mod_cast Nat.le_add_right n n)).1
  rw [NNReal.coe_natCast,NNReal.coe_natCast,Nat.cast_add (R := ℝ),
    div_le_div_iff₀ (by positivity) (width_pos_nat (by omega))] at h
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem powerRadius_upper (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (powerRadius ε n : ℝ) ≤ 2 * ((n:ℝ)^ε * spatialWidth n) := by
  have ht := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop speed, eventually_ge_atTop 1] with n hn hp
  have hw := spatialWidth_lower (t := n) (by exact_mod_cast hp)
  have h1 : 1 ≤ (n:ℝ)^ε * spatialWidth n := calc
    1 ≤ beta n := beta_one_le _
    _ ≤ speed * spatialWidth n := by rw [mul_comm]; exact (div_le_iff₀ speed_pos).mp hw
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (width_pos_nat hp).le
  unfold powerRadius
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]

theorem powerRadius_card (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ((window 0 (powerRadius ε n)).card : ℝ) ≤ 5 * (n:ℝ)^2 := by
  filter_upwards [powerRadius_upper hε, eventually_ge_atTop 1] with n hn hp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hp
  have hw : spatialWidth n ≤ (n : ℝ) := by simpa using spatialWidth_le n
  have h2 : (n:ℝ)^ε ≤ n := by simpa using rpow_le_rpow_of_exponent_le h1 hε'
  have h3 := mul_le_mul h2 hw (width_pos_nat hp).le (by positivity)
  rw [window_card]
  push_cast
  nlinarith

theorem smaller_power (h : ε < d) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^ε < (n:ℝ)^d := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop C, eventually_gt_atTop 0] with n hn hp
  change C < (n : ℝ)^(d-ε) at hn
  rw [rpow_sub (by positivity)] at hn
  exact (lt_div_iff₀ (by positivity)).mp hn

theorem powerRadius_window (hε : 0 < ε) (hd : ε < d) :
    ∀ᶠ n : ℕ in atTop, powerRadius ε n + powerRadius ε n ≤ ⌊(n:ℝ)^d * spatialWidth n⌋₊ := by
  filter_upwards [powerRadius_upper hε, smaller_power hd 4, eventually_gt_atTop 0] with n hn h hp
  apply Nat.le_floor
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_right h.le (width_pos_nat hp).le]

theorem powerRadius_double_lower (hε : 0 ≤ ε) (hn : 0 < n) :
    (n:ℝ)^ε * spatialWidth n ≤ powerRadius ε (n+n) := by
  refine le_trans ?_ (powerRadius_lower ε (n+n))
  have h := Nat.le_add_right n n
  exact mul_le_mul (rpow_le_rpow (by positivity) (by exact_mod_cast h) hε)
    (spatialWidth_mono (by exact_mod_cast hn) (by exact_mod_cast h)) (width_pos_nat hn).le
    (by positivity)

theorem powerRadius_separate (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 2 * powerRadius (ε/2) (n+n) < powerRadius ε n := by
  filter_upwards [tendsto_twice.eventually (powerRadius_upper (half_pos hε)),
    smaller_power (half_lt_self hε) 16, eventually_gt_atTop 0] with n hn hh hp
  have he : ((n+n:ℕ):ℝ)^(ε/2) ≤ 2 * (n:ℝ)^(ε/2) := by
    rw [Nat.cast_add,← two_mul,mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : ε/2 ≤ 1)).trans_eq (rpow_one _)
  have hw := width_pos_nat hp
  have h := mul_le_mul he (double_width hp) (width_pos_nat (by omega)).le (by positivity)
  have hs := mul_lt_mul_of_pos_right hh hw
  have hR := powerRadius_lower ε n
  change (powerRadius (ε/2) (n+n) : ℝ) ≤ _ at hn
  have : 2 * (powerRadius (ε/2) (n+n) : ℝ) < powerRadius ε n := by linarith
  exact_mod_cast this

theorem width_double_le_powerRadius (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, spatialWidth (n+n : ℕ) ≤ powerRadius ε n := by
  have ht := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 2, eventually_gt_atTop 0] with n hn hp
  exact (double_width hp).trans ((mul_le_mul_of_nonneg_right hn (width_pos_nat hp).le).trans
    (powerRadius_lower _ _))

end Response

end
end KPZ
