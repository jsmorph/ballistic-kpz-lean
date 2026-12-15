module

public import KPZ.Flat.Endpoints
public import KPZ.Jump.Theorem
public import KPZ.GOE.Reduction

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open Equilibrium Fields

def ReferenceLaw (μ : ProbabilityMeasure ℝ) :=
  ∀ σ : LineLaw, Brownian.Law σ 2 → Growth σ →
    ∃ Q : FieldLaw, Normalized σ Q ∧ Spatial.OutputBound σ Q ∧ Adjoint σ Q ∧
      Slabs.Realizes Q μ (cubeScale 4)⁻¹

theorem identify {μ : ProbabilityMeasure ℝ} (hr : ReferenceLaw μ)
    {ρ : ProbabilityMeasure Profile}
    (hρ : StationarySlopes ρ) : FlatIdentification ρ μ := by
  intro κ A₀ W₀ σ P V hl hb hV hp
  have hs := zoom_sublinear hV (Profiles.sublinear hρ hl)
  obtain ⟨Q,hq,ho,ha,hm⟩ := hr _ hp.brownian hs
  exact realizes hp hq hs ha (Jump.averaged hp hq (Spatial.output hρ hl hb hV) ho ha) hm

theorem one_point (h : GOE.MatrixLimit)
    (hl : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ Response.LocalExchange ζ)
    (hr : ReferenceLaw h.limit) :
    FlatOnePointLaw :=
  GOE.flat_one_point h hl (fun _ => identify hr)

end
end KPZ.Flat
