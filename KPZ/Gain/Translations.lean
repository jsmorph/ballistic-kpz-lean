module

public import KPZ.HeightMoments.Variance
public import KPZ.Intrinsic.Limits

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
open scoped NNReal BigOperators
open Calibration Fields Intervals Comparison.Endpoint

variable {s t : ℝ≥0} {x y : ℤ} {M n i : ℕ} {A r C p : ℝ}

def column (s : ℝ≥0) (i : ℕ) : ℤ := i * (⌊spatialWidth s⌋₊ : ℤ)

@[simp] theorem column_zero (s : ℝ≥0) : column s 0 = 0 := by simp [column]

theorem column_step (hs : 0 < s) (i : ℕ) :
    |(column s (i+1):ℝ) - column s i| ≤ spatialWidth s := by
  unfold column
  push_cast
  rw [add_mul,one_mul,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.floor_le (spatialWidth_pos hs).le

def translated (s t : ℝ≥0) (i : ℕ) (ω : Slice) :=
  Q0 t (column s i) (column s i) ω / beta s

def spatialAverage (s t : ℝ≥0) (M : ℕ) (ω : Slice) :=
  𝔼 i : Fin M, translated s t i ω

theorem measurable_translated (s t : ℝ≥0) (i : ℕ) : Measurable (translated s t i) :=
  (measurable_Q0 _ _ _).div_const _

theorem translated_square (s t : ℝ≥0) (i : ℕ) : MemLp (translated s t i) 2 (clocks t) := by
  have h : MemLp (Q0 t 0 0) 2 (clocks t) :=
    (memLp_const (speed*t)).sub (HeightMoments.vertical_range.square t)
  have hm : Q0 t 0 0 ∘ relabel (Equiv.addRight (column s i)) =
      Q0 t (column s i) (column s i) := by
    funext ω
    simp [Q0,score0,score_shift]
  have hi := h.comp_measurePreserving (relabel_clocks (Equiv.addRight (column s i)) t)
  rw [hm] at hi
  unfold translated
  simp only [div_eq_mul_inv]
  exact hi.mul_const _

theorem measurable_spatialAverage (s t : ℝ≥0) (M : ℕ) : Measurable (spatialAverage s t M) := by
  unfold spatialAverage
  simp only [Finset.expect_eq_sum_div_card]
  exact (Finset.measurable_fun_sum Finset.univ (fun (i : Fin M) _ => measurable_translated s t i)).div_const _

theorem spatialAverage_square (s t : ℝ≥0) (M : ℕ) :
    MemLp (spatialAverage s t M) 2 (clocks t) := by
  unfold spatialAverage
  simp only [Finset.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv]
  exact (memLp_finsetSum Finset.univ (fun (i : Fin M) _ => translated_square s t i)).mul_const _

theorem spatialAverage_mean (s t : ℝ≥0) (M : ℕ) :
    0 ≤ ∫ ω, spatialAverage s t M ω ∂clocks t := by
  simp only [spatialAverage, Finset.expect_eq_sum_div_card, integral_div]
  rw [integral_finsetSum Finset.univ (fun (i : Fin M) _ => (translated_square s t i).integrable one_le_two)]
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
  simp only [translated, integral_div, Q0_mean, sub_self]
  exact div_nonneg (B_nonneg _ _) (beta_pos _).le

end
end KPZ.Gain
