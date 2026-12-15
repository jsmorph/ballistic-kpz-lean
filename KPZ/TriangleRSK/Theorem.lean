module

public import KPZ.TriangleRSK.Balance
public import KPZ.TriangleRSK.Value

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

/-- Tropical RSK on a staircase.  Antidiagonal updates give a
volume-preserving equivalence on the entire real coordinate space. -/
theorem rsk (n : ℕ) :
    ∃ F : Table n ≃ᵐ Table n, MeasurePreserving F volume volume ∧
      (∀ u : ℝ, 0 ≤ u → ∀ x, F x ∈ pattern n u ↔ (∀ p, 0 ≤ x p) ∧ value x ≤ u) ∧
      (∀ x, alternating (F x) = ∑ p, x p) := by
  refine ⟨RSK.stages n n,RSK.stages_volume n n,fun u hu x => ?_,RSK.trace⟩
  simp only [pattern,Set.mem_ofPred_eq,RSK.increasing]
  exact and_congr_right (fun hx => (RSK.value_iff hx hu).symm)

end
end KPZ.Triangle
