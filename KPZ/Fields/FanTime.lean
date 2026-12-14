module

public import KPZ.Fields.Fans

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

namespace Fan

variable {t : ℝ≥0} {m n k : ℕ}

def duration (t : ℝ≥0) (n : ℕ) := t / 2^n

def depth (t : ℝ≥0) := Nat.log 4 ⌊(t : ℝ)⌋₊

theorem duration_real (t : ℝ≥0) (n : ℕ) : (duration t n : ℝ) = t / 2^n := by
  simp [duration]

theorem duration_le (t : ℝ≥0) (n : ℕ) : duration t n ≤ t :=
  div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))

theorem duration_step (t : ℝ≥0) (n : ℕ) :
    t - duration t n + duration t (n+1) = t - duration t (n+1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add,NNReal.coe_sub (duration_le _ _),NNReal.coe_sub (duration_le _ _),
    duration_real,duration_real,pow_succ]
  ring

theorem depth_le (ht : 1 ≤ t) (hn : n ≤ depth t) : (4 : ℝ)^n ≤ t := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hh := Nat.pow_log_le_self 4 (Nat.ne_of_gt (Nat.floor_pos.mpr ht'))
  have h : 4^n ≤ ⌊(t : ℝ)⌋₊ := (Nat.pow_le_pow_right (by decide) hn).trans hh
  exact (show (4 : ℝ)^n ≤ ⌊(t : ℝ)⌋₊ by exact_mod_cast h).trans (Nat.floor_le t.coe_nonneg)

theorem le_depth (t : ℝ≥0) : (t : ℝ) ≤ 4*4^depth t := by
  have hh := Nat.lt_pow_succ_log_self (show 1 < 4 by decide) ⌊(t : ℝ)⌋₊
  have hi : ⌊(t : ℝ)⌋₊ < 4*4^depth t := by rwa [pow_succ'] at hh
  have hl := (Nat.floor_lt t.coe_nonneg).mp hi
  push_cast at hl
  exact hl.le

theorem duration_lower (ht : 1 ≤ t) (hn : n ≤ depth t) : √(t : ℝ) ≤ duration t n := by
  have hh : ((2 : ℝ)^n)^2 ≤ t := by
    rw [← pow_mul,mul_comm n, pow_mul]
    norm_num
    exact depth_le ht hn
  have hp : 0 < (2 : ℝ)^n := by positivity
  rw [duration_real,sqrt_le_iff,div_pow]
  refine ⟨by positivity,?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh t.coe_nonneg).trans_eq (sq _).symm

theorem width_lower (ht : 0 < t) (n : ℕ) :
    spatialWidth t ≤ 2^n * spatialWidth (duration t n) := by
  have hp : 0 < duration t n := by unfold duration; positivity
  have hw := angularWidth_antitone hp (duration_le _ _)
  change (t : ℝ)*angularWidth t ≤ 2^n*((duration t n : ℝ)*angularWidth (duration t n))
  rw [← mul_assoc,duration_real,mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left hw t.coe_nonneg

theorem mesh_width (ht : 0 < t) (hm : (m : ℝ) ≤ 10 * spatialWidth t)
    (hk : k ≤ n+1) (hw : 1 ≤ spatialWidth (duration t k)) :
    (m : ℝ)/2^n + 1 ≤ 32 * spatialWidth (duration t k) := by
  have hl := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  rw [pow_succ] at hl
  have he := (width_lower ht k).trans
    (mul_le_mul_of_nonneg_right hl (zero_le_one.trans hw))
  have h : (m : ℝ)/2^n ≤ 20 * spatialWidth (duration t k) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem site_count_bound (t : ℝ≥0) (hm : (m : ℝ) ≤ 10 * spatialWidth t) :
    (pairCount (node (depth t) : Fin m → ℤ) site : ℝ) ≤ 40 * 4^depth t := by
  apply le_trans (Nat.cast_le.mpr (sites_count m _))
  linarith [spatialWidth_le t,le_depth t]

end Fan

end
end KPZ.Fields
