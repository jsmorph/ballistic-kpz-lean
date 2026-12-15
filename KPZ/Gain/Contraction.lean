module

public import KPZ.Response.BetaUpperGrowth
public import KPZ.Calibration.SpatialWidth

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
open scoped NNReal
open Calibration Response

variable {s t D S : ℝ≥0} {a : ℝ}

theorem power_saving {d : ℝ} (hd : 1 < d) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ √d / 2 ≤ d ^ a := by
  have hd₀ := zero_lt_one.trans hd
  let b := min (1/4) (log 2/log d)
  have hb : 0 < b := lt_min (by norm_num) (div_pos (log_pos (by norm_num)) (log_pos hd))
  have hs : b ≤ 1/4 := min_le_left _ _
  refine ⟨1/2-b,by linarith,by linarith,?_⟩
  have he : d^b ≤ 2 := by
    rw [rpow_def_of_pos hd₀, ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    exact (le_div_iff₀' (log_pos hd)).mp (min_le_right _ _)
  rw [sqrt_eq_rpow, rpow_sub hd₀]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) he

theorem iterate (hd : 1 < D) (ha : 0 < a) (hs : S ≤ s) (hs₀ : 0 < s) (hst : s ≤ t)
    (h : ∀ r : ℝ≥0, S ≤ r → beta (D*r) ≤ (D:ℝ)^a * beta r) :
    beta t ≤ (D:ℝ)^a * ((t:ℝ)/s)^a * beta s := by
  have hd' : (1:ℝ) < D := by exact_mod_cast hd
  have hd₀ := zero_lt_one.trans hd
  have hi (k : ℕ) : beta (D^k*s) ≤ ((D:ℝ)^k)^a * beta s := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : S ≤ D^k*s := hs.trans (le_mul_of_one_le_left hs₀.le (one_le_pow₀ hd.le))
      rw [pow_succ',pow_succ',mul_assoc,mul_rpow (by positivity) (by positivity),mul_assoc]
      exact (h _ hle).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hs₀).mpr hst) hd
  have hk₀ : (D:ℝ)^k ≤ (t:ℝ)/s := by exact_mod_cast hk
  have hle := (beta_mono (hs₀.trans_le hst) ((div_le_iff₀ hs₀).mp hk'.le)).trans (hi (k+1))
  rw [pow_succ',mul_rpow (by positivity) (by positivity)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hk₀ ha.le) (by positivity))
    (beta_pos _).le)

theorem beta_upper_of_contraction (hd : 1 < D)
    (h : ∀ᶠ s : ℝ≥0 in atTop, beta (D*s) ≤ √(D:ℝ)/2 * beta s) :
    BetaUpperGrowth := by
  have hd' : (1:ℝ) < D := by exact_mod_cast hd
  obtain ⟨a, ha, ha' ,hx⟩ := power_saving hd'
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have hT₁ := (hT T le_rfl).2
  have hT₀ := zero_lt_one.trans_le hT₁
  refine ⟨T * (D:ℝ)^a, 1/2-a, by positivity, sub_pos.mpr ha', ?_⟩
  intro s t hs ht
  have hs₀ := zero_lt_one.trans_le hs
  have hi := iterate hd ha (le_mul_of_one_le_right hT₀.le hs) (mul_pos hT₀ hs₀)
    (mul_le_mul_of_nonneg_left ht hT₀.le) (fun r hr => (hT r hr).1.trans
      (mul_le_mul_of_nonneg_right hx (beta_pos _).le))
  rw [NNReal.coe_mul, NNReal.coe_mul, mul_div_mul_left _ _ (NNReal.coe_pos.mpr hT₀).ne'] at hi
  have hm : s ≤ T*s := le_mul_of_one_le_left hs₀.le hT₁
  have hb := (div_le_div_iff₀ (NNReal.coe_pos.mpr (hs₀.trans_le hm))
    (beta_pos _)).mp (beta_ratio hs₀ hm)
  rw [NNReal.coe_mul] at hb
  have hu : beta (T*s) ≤ T * beta s := by
    apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hs₀)
    linarith only [hb]
  rw [div_le_iff₀ (beta_pos _), sub_sub_cancel]
  refine ((beta_mono (hs₀.trans_le ht) (le_mul_of_one_le_left (hs₀.le.trans ht) hT₁)).trans
    hi).trans ?_
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

end
end KPZ.Gain
