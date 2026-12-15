module

public import KPZ.Response.AnnulusFree
public import KPZ.Response.LineMeeting
public import KPZ.Response.NestLayer

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

def SliceFault (N : ℝ≥0) (J : Prizes) (a b : ℝ) (B : Box) (A L : ℝ)
    (u : Option ℝ) : Set Input :=
  {y | ∃ i v j w x f z g,
    (Annulus.objective J N).Near y L i v ∧ (Annulus.objective J N).Near y L j w ∧
    Coarse.Part y 0 a b N (J.site i) v x f ∧ Coarse.Part y 0 a b N (J.site j) w z g ∧
    inside B x f ∧ inside B z g ∧ -A ≤ Band.earned a b f ∧ -A ≤ Band.earned a b g ∧
    match u with
    | none => Coarse.Apart (read y a b) x f z g
    | some W => W < |(x:ℝ)-z|}

end
end Nest

end Coordinates

end Response

end KPZ
