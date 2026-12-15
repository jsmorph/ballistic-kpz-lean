module

public import KPZ.Reference.Coercivity
public import KPZ.Reference.FlatScale
public import KPZ.Reference.Current
public import KPZ.ReferenceSpatial.Theorem
public import KPZ.ReferenceShape.Theorem
public import KPZ.Flat.Comparison

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}

theorem quadratic_shape (hQ : Laws.Limit Q) (ha : Approximation Q) : QuadraticShape Q :=
  ReferenceShape.shape ha hQ.toInvariants (hQ.geometry.mono fun _ h => h.planar)

theorem reference {μ : ProbabilityMeasure ℝ} (hQ : Laws.Limit Q)
    (ha : Approximation Q)
    (hf : Slabs.Realizes Q μ (cubeScale 4)⁻¹) :
    Flat.ReferenceLaw μ := by
  intro σ hb hs
  have hq := quadratic_shape hQ ha
  have hc := coercivity hQ hq
  have hn := normalized hb hs hQ hc hq ha
  exact ⟨Q,hn,(ReferenceSpatial.kernel ha hq).output hn.bounds,ha.adjoint hb hs hQ hc,hf⟩

theorem one_point (h : GOE.MatrixLimit)
    (hl : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ Response.LocalExchange ζ)
    (hQ : Laws.Limit Q)
    (ha : Approximation Q)
    (hf : Slabs.Realizes Q h.limit (cubeScale 4)⁻¹) :
    FlatOnePointLaw :=
  Flat.one_point h hl (reference hQ ha hf)

theorem reference_of_flat {μ : ProbabilityMeasure ℝ}
    (hQ : Laws.Limit Q) (ha : Approximation Q)
    (hf : FlatLimit μ) :
    Flat.ReferenceLaw μ := by
  intro σ hb hs
  have hq := quadratic_shape hQ ha
  have hn := normalized hb hs hQ (coercivity hQ hq) hq ha
  exact reference hQ ha (ha.realizes hs hn hf) σ hb hs

theorem one_point_of_flat (h : GOE.MatrixLimit)
    (hl : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ Response.LocalExchange ζ)
    (hQ : Laws.Limit Q) (ha : Approximation Q)
    (hf : FlatLimit h.limit) :
    FlatOnePointLaw :=
  Flat.one_point h hl (reference_of_flat hQ ha hf)

end
end KPZ.Reference
