module

public import KPZ.ReferenceCompact.Geometry

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Drift (QuadraticShape)
open KPZDirectedLandscape
open scoped Intrinsic
open Geodesics
open Reference (Approximation)
variable {Q : FieldLaw} {κ : ℕ → ℕ}

theorem limit (hc : Converges κ Q) (hκ : StrictMono κ) :
    Laws.Limit Q ∧ QuadraticShape Q ∧ Approximation Q := by
  obtain ⟨γ,h⟩ := hc.joint hκ
  have hg := h.geometry hc
  exact ⟨⟨h.invariants,hg,composition_of_geometry hg,hc.moments⟩,h.shape,h.approximation⟩

theorem reference :
    ∃ Q : FieldLaw, Laws.Limit Q ∧ QuadraticShape Q ∧ Approximation Q := by
  obtain ⟨Q,κ,hκ,hc⟩ := subsequence
  exact ⟨Q,limit hc hκ⟩

end
end KPZ.ReferenceCompact
