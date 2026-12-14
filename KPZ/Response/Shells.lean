module

public import KPZ.Response.ExcursionTail

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

def shell (t : ℝ≥0) (j : ℕ) := (j+1) * cellSize t

theorem shell_size {t : ℝ≥0} (ht : 1 ≤ t) (j : ℕ) :
    (shell t j : ℝ) ≤ 10*((j:ℝ)+1) * spatialWidth t := by
  have hw := spatialWidth_pos (zero_lt_one.trans_le ht)
  have hs : 1 ≤ 9 * spatialWidth t := by
    have hh := (div_le_iff₀ speed_pos).mp (spatialWidth_lower ht)
    linarith [beta_one_le t,mul_le_mul_of_nonneg_right speed_le_nine hw.le]
  rw [shell,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (10:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Nat.ceil_lt_add_one hw.le).le.trans (by linarith)) (by positivity)

theorem exists_shell {t : ℝ≥0} (ht : 0 < t) (x : ℤ) :
    ∃ j : ℕ, j * spatialWidth t ≤ |(x:ℝ)| ∧ x.natAbs ≤ shell t j := by
  have hw := spatialWidth_pos ht
  let j := ⌊|(x:ℝ)| / spatialWidth t⌋₊
  refine ⟨j,(le_div_iff₀ hw).mp (Nat.floor_le (by positivity)),?_⟩
  rw [← Nat.cast_le (α := ℝ),cast_abs_int,shell,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le.trans
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))

theorem union_real_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} [Countable ι]
    {E : ι → Set Ω} {b : ι → ℝ} (hb : Summable b) (h : ∀ j, μ.real (E j) ≤ b j) :
    μ.real (⋃ j, E j) ≤ ∑' j, b j := by
  have hp (j : ι) := measureReal_nonneg.trans (h j)
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp),ofReal_measureReal,
    ENNReal.ofReal_tsum_of_nonneg hp hb]
  apply (measure_iUnion_le _).trans
  apply tsum_le_tsum
  intro j
  change μ (E j) ≤ ENNReal.ofReal (b j)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h j)

private theorem weight_le {u a : ℝ} {m r : ℕ} (hu : 1 ≤ u) (ha : 0 < a) (ha' : a ≤ 1)
    (j : ℕ) :
    ((j:ℝ)+1)^r / (u + a*j)^(m+r+2) ≤
      (1 / a^(r+2) / u^m) * (1 / ((j:ℝ)+1)^2) := by
  have hp := zero_lt_one.trans_le hu
  have h₁ : a*((j:ℝ)+1) ≤ u+a*j := by linarith
  have h₂ : u ≤ u+a*j := le_add_of_nonneg_right (by positivity)
  have h := mul_le_mul (pow_le_pow_left₀ hp.le h₂ m)
    (pow_le_pow_left₀ (by positivity) h₁ (r+2)) (by positivity) (by positivity)
  rw [← pow_add,← Nat.add_assoc,mul_pow,pow_add ((j:ℝ)+1)] at h
  field_simp
  rw [mul_comm (j:ℝ) a]
  linarith

def shellSum := ∑' j : ℕ, 1 / ((j:ℝ)+1)^2

theorem shell_summable : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
  simpa [rpow_two] using (summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)

theorem shellSum_pos : 0 < shellSum := by
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / ((0:ℕ)+1:ℝ)^2)
    (shell_summable.le_tsum 0 (fun _ _ => by positivity))

theorem shell_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {u a C : ℝ} {m r : ℕ} {E : ℕ → Set Ω}
    (hu : 1 ≤ u) (ha : 0 < a) (ha' : a ≤ 1) (hC : 0 ≤ C)
    (he : ∀ j : ℕ, μ.real (E j) ≤ C * ((j:ℝ)+1)^r / (u + a*j)^(m+r+2)) :
    μ.real (⋃ j, E j) ≤ (C / a^(r+2) * shellSum) / u^m := by
  have hs := shell_summable.mul_left (C * (1/a^(r+2)/u^m))
  apply (union_real_bound hs ?_).trans_eq
  · rw [tsum_mul_left,shellSum]
    ring
  intro j
  apply (he j).trans
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_le hu ha ha' _) hC

end Response

end
end KPZ
