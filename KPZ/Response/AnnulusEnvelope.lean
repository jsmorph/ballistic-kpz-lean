module

public import KPZ.Response.AnnulusInitial
public import KPZ.Series

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal
open Truncation

def wide (n : ℝ≥0) (x : ℤ) := exp (-(1/16*|(x:ℝ)|)) + envelope n x

theorem wide_pos (n : ℝ≥0) (x : ℤ) : 0 < wide n x :=
  add_pos (exp_pos _) (envelope_pos _ _)

theorem summable_wide (n : ℝ≥0) : Summable (wide n) :=
  (summable_exp_abs (by norm_num : (0:ℝ) < 1/16)).add (summable_envelope n)

theorem wide_sum :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℝ≥0, 1 ≤ (n:ℝ) → ∑' x, wide n x ≤ K*(n:ℝ)^4 := by
  let A := ∑' x : ℤ, exp (-(1/16*|(x:ℝ)|))
  have hA : 0 ≤ A := tsum_nonneg fun _ => (exp_pos _).le
  obtain ⟨K,hK,hk⟩ := envelope_sum
  refine ⟨A+K,by positivity,fun n hn => ?_⟩
  unfold wide
  rw [(summable_exp_abs (by norm_num : (0:ℝ) < 1/16)).tsum_add (summable_envelope n),add_mul]
  exact add_le_add (le_mul_of_one_le_right hA (one_le_pow₀ hn)) (hk _ hn)

theorem wide_sq (n : ℝ≥0) (x : ℤ) : envelope n x ≤ wide n x ^ 2 := by
  have h : exp (-(x.natAbs:ℝ)/8) = exp (-(1/16*|(x:ℝ)|))^2 := by
    rw [sq,← exp_add,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    congr 1
    ring
  unfold wide envelope
  rw [h]
  split <;> nlinarith [exp_pos (-(1/16*|(x:ℝ)|)),sq_nonneg (exp (-(1/16*|(x:ℝ)|))^2)]

theorem wide_bound (n : ℝ≥0) (x : ℤ) (δ : ℝ) :
    (δ^2 * envelope n x)^2 + (if x ∈ sites n then 2*(δ^2)^2 else 0) ≤
      ((2*δ*wide n x)^2)^2 := by
  have h₁ : (δ^2 * envelope n x)^2 ≤ (δ^2 * wide n x ^ 2)^2 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (envelope_pos _ _).le)
      (mul_le_mul_of_nonneg_left (wide_sq n x) (sq_nonneg _)) _
  have h₂ : (if x ∈ sites n then 2*(δ^2)^2 else 0) ≤ 2*(δ^2 * wide n x ^ 2)^2 := by
    split
    next h =>
      have hw : 1 ≤ wide n x ^ 2 := le_trans (by simp [envelope,h]; positivity) (wide_sq n x)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
        (le_mul_of_one_le_right (sq_nonneg _) hw) _) (by norm_num)
    next => positivity
  refine (add_le_add h₁ h₂).trans ?_
  nlinarith only [sq_nonneg (δ^2 * wide n x ^ 2)]

end Annulus

end Coordinates

end Response

end
end KPZ
