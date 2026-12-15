module

public import KPZ.Schur.Formula
public import KPZ.SchurGram.Theorem
public import KPZ.LaguerreEdge.Theorem

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

theorem airy_limit : AiryLimit := by
  intro s
  have h := Schur.convergence s (LaguerreEdge.tendsto_scaled s) (LaguerreEdge.scaled_bound s)
  exact h.congr' ((Schur.threshold_nonneg s).mono fun m hm => (Schur.finite m hm).symm)

theorem flat_exponential : Reference.FlatLimit GOE.tracyWidom := flat_limit airy_limit

theorem reference : Flat.ReferenceLaw GOE.tracyWidom :=
  Reference.reference_of_flat flat_exponential

theorem one_point_of_meeting (hm : Response.Coordinates.Shell.MeetingInput) :
    FlatOnePointLaw :=
  one_point hm airy_limit

end
end KPZ.Triangle
