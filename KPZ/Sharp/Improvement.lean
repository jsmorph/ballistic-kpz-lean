module

public import KPZ.Sharp.Transit.Available

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem improves_of_large (g : Grid) (h : Transit.slopeCost*g.s ≤ Choice.tolerance) :
    Improves g := Choice.improves (Transit.available g) h

theorem improves_eventually :
    ∀ᶠ d : ℕ in atTop, ∀ hd : 100 ≤ d, Improves ⟨d,hd⟩ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Transit.slopeCost/Choice.tolerance))] with d hd h
  apply improves_of_large
  change Transit.slopeCost*(1/(d:ℝ)) ≤ _
  rw [← div_eq_mul_one_div,div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < d)),mul_comm]
  exact (div_le_iff₀ Choice.tol_pos).mp hd

theorem improvement : ∃ g : Grid, Improves g := by
  obtain ⟨d,ha,h⟩ := (improves_eventually.and (eventually_ge_atTop 100)).exists
  exact ⟨⟨d,h⟩,ha h⟩

end
end KPZ.Sharp
