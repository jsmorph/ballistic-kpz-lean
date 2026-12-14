module

public import KPZ.Fields.ContactGaps

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Calibration Real

variable {α : ℝ} {i j : ℕ}

/-- The pressure envelope of §17 on dyadic times indexed by i. -/
def amplitude (α : ℝ) : ℕ → ℝ
  | 0 => beta 1
  | i+1 => max (2^α * amplitude α i) (beta (2^(i+1)))

def price (α : ℝ) (i : ℕ) := amplitude α i / 2^i

def angle (α : ℝ) (i : ℕ) := width (price α i)

def Touch (α : ℝ) (i : ℕ) := amplitude α i = beta (2^i)

def excess (α : ℝ) (i : ℕ) := log (amplitude α i) - i*(α*log 2)

def depth (α : ℝ) (i : ℕ) := -log (angle α i)

theorem beta_le_amplitude (α : ℝ) (i : ℕ) : beta (2^i) ≤ amplitude α i := by
  cases i with
  | zero => simp [amplitude]
  | succ i => exact le_max_right _ _

theorem amplitude_one (α : ℝ) (i : ℕ) : 1 ≤ amplitude α i :=
  (beta_one_le _).trans (beta_le_amplitude _ _)

theorem amplitude_pos (α : ℝ) (i : ℕ) : 0 < amplitude α i :=
  zero_lt_one.trans_le (amplitude_one _ _)

theorem price_pos (α : ℝ) (i : ℕ) : 0 < price α i := div_pos (amplitude_pos _ _) (by positivity)

theorem angle_pos (α : ℝ) (i : ℕ) : 0 < angle α i := width_pos (price_pos _ _)

theorem angle_one (α : ℝ) (i : ℕ) : angle α i ≤ 1 := (width_mem (price_pos _ _).le).2

theorem angular_le (α : ℝ) (i : ℕ) : angularWidth (2^i) ≤ angle α i := by
  apply width_mono (beta_div_pos (by positivity)).le (price_pos _ _).le
  push_cast
  exact div_le_div_of_nonneg_right (beta_le_amplitude _ _) (by positivity)

theorem Touch.angle_eq (h : Touch α i) : angle α i = angularWidth (2^i) := by
  simp [angle,price,angularWidth,show amplitude α i = beta (2^i) from h]

theorem growth (α : ℝ) (i n : ℕ) : (2^α)^n * amplitude α i ≤ amplitude α (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc,amplitude]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (le_max_left _ _)

theorem amplitude_mono (hα : 0 ≤ α) : Monotone (amplitude α) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (le_mul_of_one_le_left (amplitude_pos _ _).le (one_le_rpow (by norm_num) hα)).trans
    (le_max_left _ _)

theorem slow_growth (hα : α ≤ 1) (i : ℕ) : amplitude α (i+1) ≤ 2*amplitude α i := by
  rw [amplitude]
  apply max_le
  · exact mul_le_mul_of_nonneg_right
      (by simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα)
      (amplitude_pos _ _).le
  have h := beta_div_antitone (by positivity : 0 < (2:ℝ≥0)^i)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0) ≤ 2) (Nat.le_succ i))
  push_cast at h
  rw [pow_succ' (2:ℝ) i,div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left (beta_le_amplitude _ _) (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^i)
  linarith only [h]

theorem price_anti (hα : α ≤ 1) : Antitone (price α) := by
  apply antitone_nat_of_succ_le
  intro i
  unfold price
  rw [pow_succ',div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (slow_growth hα i) (by positivity : (0:ℝ) ≤ 2^i)]

theorem angle_anti (hα : α ≤ 1) : Antitone (angle α) :=
  fun _ _ hij => width_mono (price_pos _ _).le (price_pos _ _).le (price_anti hα hij)

theorem depth_mono (hα : α ≤ 1) : Monotone (depth α) :=
  fun _ _ hij => neg_le_neg (log_le_log (angle_pos _ _) (angle_anti hα hij))

theorem excess_step (hα : 0 ≤ α) (hα' : α ≤ 1) (i : ℕ) :
    excess α (i+1) ≤ excess α i + 1 := by
  have h := log_le_log (amplitude_pos _ _) (slow_growth hα' i)
  rw [log_mul (by norm_num) (amplitude_pos α i).ne'] at h
  unfold excess
  push_cast
  linarith only [h,mul_nonneg hα (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem touch_of_rise (i : ℕ) (h : excess α i < excess α (i+1)) : Touch α (i+1) := by
  unfold Touch
  rw [amplitude,max_eq_right_iff]
  by_contra! he
  unfold excess at h
  rw [amplitude,max_eq_left he.le,log_mul (by positivity) (amplitude_pos _ _).ne',
    log_rpow (by norm_num)] at h
  push_cast at h
  linarith

end Contact

end
end KPZ.Fields
