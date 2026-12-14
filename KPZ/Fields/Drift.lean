module

public import KPZ.Fields.Dyadic

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

def outward (t : ℝ≥0) (x : ℤ) := 2 * (x + (cellSize t : ℤ))

def shifted (t : ℝ≥0) (x : ℤ) : ℕ → ℤ
  | 0 => x
  | n+1 => outward (dyadic t n) (shifted t x n)

theorem shifted_nonneg (t : ℝ≥0) {x : ℤ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ shifted t x n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [shifted,outward]
    positivity

theorem shifted_step (t : ℝ≥0) (x : ℤ) (n : ℕ) :
    (shifted t x (n+1) : ℝ) / dyadic t (n+1) =
      (shifted t x n : ℝ) / dyadic t n + (cellSize (dyadic t n) : ℝ) / dyadic t n := by
  rw [shifted,outward,dyadic_succ,NNReal.coe_add,← two_mul,← add_div]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem cell_angle {s : ℝ≥0} (hs : 0 < s) (hw : 1 ≤ spatialWidth s) :
    (cellSize s : ℝ)/s ≤ 2 * angularWidth s := by
  rw [div_le_iff₀ (NNReal.coe_pos.mpr hs),mul_assoc,mul_comm (angularWidth s),← spatialWidth]
  unfold cellSize
  linarith [Nat.ceil_lt_add_one (spatialWidth_pos hs).le]

theorem drift_control (hg : BetaGrowth) (ha : AngularContraction) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, ∀ n : ℕ,
      |(shifted t x n : ℝ)/dyadic t n - (x : ℝ)/t| ≤ R * angularWidth t := by
  obtain ⟨r,hr,hr',hh⟩ := ha.geometric
  refine ⟨4*(1-r)⁻¹,mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr hr')),?_⟩
  filter_upwards [hh,eventually_gt_atTop 0,along_dyadics ((spatialWidth_tendsto hg).eventually_ge_atTop 1)]
    with t h ht hw x
  have hp := angularWidth_pos ht
  have h₁ (n : ℕ) : |(shifted t x n : ℝ)/dyadic t n - (x : ℝ)/t| ≤
      (∑ i ∈ Finset.range n, r^i) * (4*angularWidth t) := by
    induction n with
    | zero => simp [shifted]
    | succ n ih =>
      rw [shifted_step,add_sub_right_comm,Finset.sum_range_succ,add_mul]
      apply (abs_add_le _ _).trans
      apply add_le_add ih
      rw [abs_of_nonneg (by positivity)]
      have he := cell_angle (ht.trans_le (le_dyadic t n)) (hw n)
      linarith only [he,(h n).1]
  intro n
  have hs := (summable_geometric_of_lt_one hr.le hr').sum_le_tsum
    (Finset.range n) fun _ _ => by positivity
  rw [tsum_geometric_of_lt_one hr.le hr'] at hs
  exact (h₁ n).trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring))

end
end KPZ.Fields
