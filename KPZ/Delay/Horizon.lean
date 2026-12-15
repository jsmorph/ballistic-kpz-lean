module

public import KPZ.Delay.Finite

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

def shells (n : ℕ) := ⌈8*exp 2*log n⌉₊

def constant : ℝ := exp 1 * (8 * (8 * exp 2 + 2) + 2)^2

theorem constant_pos : 0 < constant := by unfold constant; positivity

theorem shell_cost {n : ℕ} (hn : 8 ≤ n) :
    cost (limit (shells n)) ≤ constant * (log n)^2 := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 ≤ log n := (le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mpr (by
    linarith [exp_one_lt_three])
  have h₂ : (shells n:ℝ) ≤ 8*exp 2*log n + 1 :=
    (Nat.ceil_lt_add_one (by have := zero_lt_one.trans_le h₁; positivity)).le
  rw [constant,cost,mul_assoc,← mul_pow,limit]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (exp_pos _).le

theorem miss_rate {n : ℕ} (hn : 8 ≤ n) :
    exp (-exp (-2)*shells n) ≤ 1/(n:ℝ)^8 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : 8*exp 2*log n ≤ shells n := Nat.le_ceil _
  calc
    _ ≤ exp (-exp (-2)*(8*exp 2*log n)) := exp_monotone
      (mul_le_mul_of_nonpos_left h₁ (neg_nonpos.mpr (exp_pos _).le))
    _ = exp (-(8*log n)) := by
      rw [exp_neg 2]
      congr 1
      field_simp
    _ = _ := by
      rw [exp_neg,one_div]
      norm_cast
      simpa [exp_log hn'] using congrArg (·⁻¹) (exp_nat_mul (log n) 8)

theorem failure_small {n : ℕ} (hn : 8 ≤ n) :
    failureBound (n^2) (shells n) ≤ 1/8 := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  rw [failureBound]
  push_cast
  calc
    _ ≤ (n:ℝ)^2 * ((21*(n:ℝ)^2) * (2 * (1/(n:ℝ)^8))) := by
      gcongr
      · nlinarith
      · exact miss_rate hn
    _ = 42/(n:ℝ)^4 := by field_simp; ring
    _ ≤ 1/8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : 0 < (8:ℝ))]
      linarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (8:ℝ)) hn' 4]

theorem long_small_at_square {n : ℕ} (hn : 8 ≤ n) :
    2*exp (-((n^2:ℕ):ℝ)) ≤ 1/8 := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<8)]
  push_cast
  nlinarith [add_one_le_exp ((n:ℝ)^2)]

end
end KPZ.Delay
