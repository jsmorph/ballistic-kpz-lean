module

public import KPZ.LaguerreEdge.Point

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre Real

variable {m i : ℕ} {x y : ℝ}

def row (m : ℕ) (x : ℝ) := m - 1 - ⌊x / delta m⌋₊

theorem row_lt (hx : ⌊x / delta m⌋₊ < m) : row m x < m := by
  unfold row
  omega

theorem cell_eventually (x : ℝ) : ∀ᶠ m : ℕ in atTop, ⌊x / delta m⌋₊ < m := by
  filter_upwards [eventually_gt_atTop 0, delta_mul_top.eventually (eventually_gt_atTop x)]
    with m hm h
  exact (Nat.floor_lt' hm.ne').2 ((div_lt_iff₀ (delta_pos hm)).2 (by rwa [mul_comm]))

theorem cell (hx : 0 ≤ x) (h : ⌊x / delta m⌋₊ < m) :
    x ≤ delta m * ((m:ℝ) - row m x) ∧ delta m * ((m:ℝ) - row m x) ≤ x + delta m := by
  have hm : 0 < m := by omega
  have hd := delta_pos hm
  have hr : (m:ℝ) - row m x = ⌊x / delta m⌋₊ + 1 := by
    rw [sub_eq_iff_eq_add]
    unfold row
    exact_mod_cast (show m = ⌊x / delta m⌋₊ + 1 + (m - 1 - ⌊x / delta m⌋₊) by omega)
  rw [hr]
  have hl := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one (x / delta m))
  have hu := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg hx hd.le))
  constructor <;> linarith

theorem pair_cell (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ⌊x / delta m⌋₊ < m) (hb : ⌊y / delta m⌋₊ < m) (hi : i ≤ 1) :
    x + y - delta m ≤ offset m (row m x + row m y + i) ∧
    offset m (row m x + row m y + i) ≤ x + y + 2 * delta m := by
  have hd := delta_pos (show 0 < m by omega)
  have h' := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ 1 by exact_mod_cast hi) hd.le
  obtain ⟨h₁,h₂⟩ := cell hx ha
  obtain ⟨h₃,h₄⟩ := cell hy hb
  unfold offset
  push_cast
  constructor <;> linarith [show 0 ≤ delta m * i by positivity]

theorem pair_limit (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : i ≤ 1) (s : ℝ) :
    Tendsto (fun m => c m * phi (row m x + row m y + i) (2 * Triangle.threshold m s))
      atTop (𝓝 (airyAi (x+y+s))) := by
  apply shifted_limit
  have h := ((cell_eventually x).and (cell_eventually y)).mono fun m hm =>
    pair_cell hx hy hm.1 hm.2 hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (h.mono fun _ a => a.1)
    (h.mono fun _ a => a.2)
  · simpa only [sub_zero] using delta_zero.const_sub (x+y)
  · simpa only [mul_zero, add_zero] using (delta_zero.const_mul 2).const_add (x+y)

end
end KPZ.LaguerreEdge
