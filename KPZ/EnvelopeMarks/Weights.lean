module

public import KPZ.Centered.Theorem

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

variable {R : ℝ}

/-- The squared change budget before the fixed constants for resampling. -/
def allowance (n : ℕ) (s : ℝ≥0) (R ξ : ℝ) :=
  (n:ℝ) * beta s ^ 2 * (R / (n*beta s))^(2*ξ)

theorem allowance_pos (hn : 1 ≤ n) (hR : 0 < R) (s : ℝ≥0) (ξ : ℝ) :
    0 < allowance n s R ξ := by
  have hb := beta_pos s
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold allowance
  positivity

theorem strong_eq (t : ℝ≥0) (x : ℤ) (ξ : ℝ) :
    strongCost t ξ x = beta t * (level t x)^ξ := by
  rw [strongCost,level,add_div,div_self (beta_pos t).ne',add_comm]

private theorem sum_power (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hn : 1 ≤ n)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hR : 0 < R) (h : ∑ i, f i ≤ R) :
    ∑ i, (f i)^ξ ≤ 2*n*(R/n)^ξ := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := div_pos hR hn₀
  have he : ∑ i, f i / (R/n) ≤ n := by
    rw [← Finset.sum_div,div_le_iff₀ hp,mul_div_cancel₀ _ hn₀.ne']
    exact h
  calc
    _ ≤ ∑ i, (1+f i/(R/n))*(R/n)^ξ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hl := div_nonneg (hf i) hp.le
      have hu : (f i/(R/n))^ξ ≤ 1+f i/(R/n) := by
        rcases le_total (f i/(R/n)) 1 with h₁|h₁
        · exact (Real.rpow_le_one hl h₁ hξ).trans (le_add_of_nonneg_right hl)
        exact (rpow_le_self_of_one_le h₁ hξ').trans (le_add_of_nonneg_left zero_le_one)
      simpa only [← mul_rpow hl hp.le,div_mul_cancel₀ _ hp.ne'] using
        mul_le_mul_of_nonneg_right hu (rpow_nonneg hp.le ξ)
    _ ≤ _ := by
      rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg hp.le _)

theorem sum_weights (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1/2) (hn : 1 ≤ n)
    (f : Fin n → ℤ) (hR : 0 < R) (h : ∑ i, (reference s (f i)+beta s) ≤ R) :
    ∑ i, strongCost s ξ (f i) ^ 2 ≤ 2*allowance n s R ξ := by
  have hb := beta_pos s
  have hl : ∑ i, level s (f i) ≤ R/beta s := by
    rw [le_div_iff₀ hb,Finset.sum_mul]
    exact le_trans (Finset.sum_le_sum fun i _ =>
      (level_mul s (f i)).le.trans (add_le_add (reference_lower _ _) le_rfl)) h
  have hh := sum_power (ξ := 2*ξ) (by linarith) (by linarith) hn
    (fun i => level s (f i)) (fun i => zero_le_one.trans (level_one _ _)) (div_pos hR hb) hl
  calc
    _ = (beta s)^2 * ∑ i, (level s (f i))^(2*ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [strong_eq,mul_pow,← rpow_two ((level s (f i))^ξ),
        ← rpow_mul (zero_le_one.trans (level_one _ _)),mul_comm ξ]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hh (sq_nonneg (beta s))).trans_eq
      rw [div_div,allowance,mul_comm (beta s) (n:ℝ)]
      ring

end
end KPZ.EnvelopeMarks
