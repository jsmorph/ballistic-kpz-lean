module

public import KPZ.Recovery.Sequence
public import KPZ.Sharp.Improvement
public import KPZ.Separation.Power
public import KPZ.Spread.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Separation Spread
open scoped NNReal
noncomputable section

/-- Theorem 8.1. -/
theorem shape_separation : PowerSeparated := by
  obtain ⟨g,hi⟩ := Sharp.improvement
  exact power_separation g.params hi (Recovery.two_periods g.params)

theorem loss_pos {u : ℝ} (hu : u ≠ 0) (hu' : |u| ≤ 1) : 0 < loss u := by
  obtain ⟨c,B,hc,_,h⟩ := shape_separation
  exact (mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr hu) B)).trans_le (h _ hu')

theorem quarter_loss : 0 < loss (1/4) := loss_pos (by norm_num) (by norm_num)

/-- Theorem 16.1 with an exponent supplied by Theorem 8.1. -/
theorem height_spread :
    ∃ κ C a : ℝ, 0 < κ ∧ 0 < C ∧ 0 < a ∧ Concentration κ C ∧
      ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → a*(t:ℝ)^κ ≤ heightVariance t :=
  shape_separation.spread

end
end KPZ
