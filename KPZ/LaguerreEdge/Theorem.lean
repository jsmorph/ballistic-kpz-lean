module

public import KPZ.LaguerreEdge.Tail

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre Real

private theorem scaled_eq {m : ℕ} {x y : ℝ} (s : ℝ)
    (ha : ⌊x / delta m⌋₊ < m) (hb : ⌊y / delta m⌋₊ < m) :
    scaled m s x y =
      (c m * phi (row m x + row m y + 0) (2 * Triangle.threshold m s) +
       c m * phi (row m x + row m y + 1) (2 * Triangle.threshold m s)) / 2 +
      tail (Triangle.threshold m s) (row m x) (row m y) / delta m := by
  rw [scaled, ite_eq_left ⟨ha,hb⟩, entry, add_div]
  unfold row
  rw [add_left_inj, delta, div_div_eq_mul_div, ← mul_add, mul_comm _ (c m)]
  rfl

theorem tendsto_scaled (s : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun m => scaled m s x y) atTop (𝓝 (airyAi (x+y+s))) := by
  have h := (((pair_limit hx hy (by decide : 0 ≤ 1) s).add
    (pair_limit hx hy (le_refl 1) s)).div_const 2).add (tail_zero s hx hy)
  rw [add_zero, add_self_div_two] at h
  refine h.congr' ?_
  filter_upwards [cell_eventually x, cell_eventually y] with m ha hb
  exact (scaled_eq s ha hb).symm

private theorem pair_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ⌊x / delta m⌋₊ < m → ⌊y / delta m⌋₊ < m → ∀ i ≤ 1,
      |c m * phi (row m x + row m y + i) (2 * Triangle.threshold m s)| ≤ C * exp (-x-y) := by
  obtain ⟨C,hC,h⟩ := uniform s
  refine ⟨C * exp 1, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, delta_zero.eventually (gt_mem_nhds zero_lt_one)]
    with m h hm hd
  intro x y hx hy ha hb i hi
  have h' := row_lt ha
  have h'' := row_lt hb
  have hu := h (row m x + row m y + i) (by omega) 0 le_rfl
  rw [mul_zero, add_zero, sub_zero] at hu
  rw [abs_mul, abs_of_pos (c_pos hm), mul_assoc C, ← exp_add]
  refine hu.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC.le)
  linarith [(pair_cell hx hy ha hb hi).1, (show delta m < 1 from hd)]

theorem scaled_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |scaled m s x y| ≤ C * exp (-x-y) := by
  obtain ⟨C,hC,h⟩ := pair_bound s
  obtain ⟨D,hD,h'⟩ := tail_decay s
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [h, h', eventually_gt_atTop 0] with m h h' hm
  intro x y hx hy
  by_cases H : ⌊x / delta m⌋₊ < m ∧ ⌊y / delta m⌋₊ < m
  · obtain ⟨ha,hb⟩ := H
    rw [scaled_eq s ha hb, add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num)]
      apply (abs_add_le _ _).trans
      rw [mul_two]
      exact add_le_add (h x y hx hy ha hb 0 (by decide)) (h x y hx hy ha hb 1 le_rfl)
    · apply (h' x y hx hy ha hb).trans
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg zero_lt_two.le (mul_nonneg (delta_pos hm).le (by positivity)))))
  rw [scaled, ite_eq_right H, abs_zero]
  positivity

end
end KPZ.LaguerreEdge
