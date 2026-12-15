module

public import KPZ.Reference.Coercivity
public import KPZ.Reference.FlatScale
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

theorem reference {μ : ProbabilityMeasure ℝ} (hQ : Laws.Limit Q)
    (hq : QuadraticShape Q) (ha : Approximation Q) (hk : Spatial.KernelBound Q)
    (hf : Slabs.Realizes Q μ (cubeScale 4)⁻¹) :
    Flat.ReferenceLaw μ := by
  intro σ hb hs
  have hc := coercivity hQ hq
  have hn := normalized hb hs hQ hc hq ha
  exact ⟨Q,hn,hk.output hn.bounds,ha.adjoint hb hs hQ hc,hf⟩

theorem one_point (h : GOE.MatrixLimit)
    (hl : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ Response.LocalExchange ζ)
    (he : Flat.ComparisonEstimate)
    (hQ : Laws.Limit Q) (hq : QuadraticShape Q)
    (ha : Approximation Q) (hk : Spatial.KernelBound Q)
    (hf : Slabs.Realizes Q h.limit (cubeScale 4)⁻¹) :
    FlatOnePointLaw :=
  Flat.one_point h hl (reference hQ hq ha hk hf) he

theorem reference_of_flat {μ : ProbabilityMeasure ℝ}
    (hQ : Laws.Limit Q) (hq : QuadraticShape Q) (ha : Approximation Q)
    (hk : Spatial.KernelBound Q) (hf : FlatLimit μ) :
    Flat.ReferenceLaw μ := by
  intro σ hb hs
  have hn := normalized hb hs hQ (coercivity hQ hq) hq ha
  exact reference hQ hq ha hk (ha.realizes hs hn hf) σ hb hs

theorem one_point_of_flat (h : GOE.MatrixLimit)
    (hl : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ Response.LocalExchange ζ)
    (he : Flat.ComparisonEstimate)
    (hQ : Laws.Limit Q) (hq : QuadraticShape Q) (ha : Approximation Q)
    (hk : Spatial.KernelBound Q) (hf : FlatLimit h.limit) :
    FlatOnePointLaw :=
  Flat.one_point h hl (reference_of_flat hQ hq ha hk hf) he

end
end KPZ.Reference
