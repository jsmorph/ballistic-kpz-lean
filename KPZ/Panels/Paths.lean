module

public import KPZ.Panels.Basic

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def Eligible (c : Setup) (B : ℕ) (L : ℝ) (N : ℕ) (ω : Inputs) (X : ℤ → ℤ) :=
  steps X ∧ (atRow c X 0).natAbs ≤ B ∧ payment c X N ω ≤ L*N

end
end KPZ.Panels
