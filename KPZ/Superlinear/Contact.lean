module

public import KPZ.Superlinear.Ratio

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

theorem smaller (hα : 0 < α) (i : ℕ) : amplitude α i ≤ amplitude (α+α) i := by
  induction i with
  | zero => simp [amplitude]
  | succ i ih =>
    simp only [amplitude]
    exact max_le_max (mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right hα.le)) ih (amplitude_pos _ _).le (by positivity)) le_rfl

theorem gaps (hα : 0 < α) (hh : ∀ᶠ i : ℕ in atTop,
    amplitude (α+α) i ≤ K*beta (2^i)) : BoundedGaps (Touch α) := by
  obtain ⟨G,hG⟩ := pow_unbounded_of_one_lt K (one_lt_rpow (by norm_num : (1:ℝ) < 2) hα)
  refine ⟨G,?_⟩
  filter_upwards [(tendsto_add_atTop_nat G).eventually hh] with i hi
  by_contra! h
  have he (j : ℕ) (hj : j ≤ G) : amplitude α (i+j) = (2^α)^j * amplitude α i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := h (i+j+1) (by omega) (by omega)
      rw [Nat.add_succ,amplitude]
      have hl : beta (2^(i+j+1)) ≤ 2^α * amplitude α (i+j) := by
        by_contra! hl
        exact ht (by rw [Touch,amplitude,max_eq_right hl.le])
      rw [max_eq_left hl,ih (by omega),pow_succ',mul_assoc]
  have hu := (growth (α+α) i G).trans hi
  have hl := (beta_le_amplitude α (i+G)).trans_eq (he G le_rfl)
  rw [rpow_add (by norm_num : (0:ℝ) < 2),mul_pow,mul_assoc] at hu
  have ht : 0 < beta (2^(i+G)) := beta_pos _
  exact (mul_lt_mul_of_pos_right hG ht).not_ge
    ((mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left (smaller hα i)
      (by positivity))) (by positivity)).trans hu)

theorem price_step (hα : 0 < α) (i j : ℕ) :
    price α i ≤ 2^j * price α (i+j) := by
  rw [price,price,pow_add,← div_div,mul_div_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right (amplitude_mono hα.le (Nat.le_add_right _ _))
    (by positivity)

end
end KPZ.Superlinear
