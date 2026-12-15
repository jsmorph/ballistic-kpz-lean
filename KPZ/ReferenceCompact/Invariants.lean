module

public import KPZ.ReferenceCompact.Slabs
public import KPZ.ReferenceCompact.Approximation
public import KPZ.ReferenceCompact.Supremum
public import KPZ.ReferenceShape.Theorem

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics

theorem Joint.invariants (h : Joint κ Q γ) : Laws.Invariants Q :=
  ⟨h.translation,h.reflection,h.reversal,h.slabs,Laws.increments h.slabs⟩

theorem Joint.shape (h : Joint κ Q γ) : Drift.QuadraticShape Q :=
  ReferenceShape.shape h.approximation h.invariants h.monge

end
end KPZ.ReferenceCompact
