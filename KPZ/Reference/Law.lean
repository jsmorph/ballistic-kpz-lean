module

public import KPZ.Reference.Current
public import KPZ.Flat.Comparison

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

theorem reference {μ : ProbabilityMeasure ℝ} (hQ : Laws.Limit Q) (hc : Coercivity Q)
    (hq : QuadraticShape Q) (ha : Approximation Q) (hk : Spatial.KernelBound Q)
    (hf : Slabs.Realizes Q μ (cubeScale 4)⁻¹) :
    Flat.ReferenceLaw μ := by
  intro σ hb hs
  have hn := normalized hb hs hQ hc hq ha
  exact ⟨Q,hn,hk.output hn.bounds,ha.adjoint hb hs hQ hc,hf⟩

theorem one_point (h : GOE.MatrixLimit)
    (hl : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ Response.LocalExchange ζ)
    (he : Flat.ComparisonEstimate)
    (hQ : Laws.Limit Q) (hc : Coercivity Q) (hq : QuadraticShape Q)
    (ha : Approximation Q) (hk : Spatial.KernelBound Q)
    (hf : Slabs.Realizes Q h.limit (cubeScale 4)⁻¹) :
    FlatOnePointLaw :=
  Flat.one_point h hl (reference hQ hc hq ha hk hf) he

end
end KPZ.Reference
