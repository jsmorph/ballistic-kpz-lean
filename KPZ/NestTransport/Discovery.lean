module

public import KPZ.NestTransport.Basic
public import KPZ.NestTests.Basic

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

def Discovered (T : Set ℝ) (B A ξ γ : ℝ) (r N : ℝ≥0) (e : Experiment) (z : Tile)
    (F : Set Input) (c : Center) (x : Input) :=
  ∃ a ∈ T, ∃ b ∈ T, 0 ≤ a ∧ b ≤ N ∧ ∃ v : Option ℝ,
    Detects B A ξ γ r N e z F c.2 a b v ∧
    ∃ J, (J = e.A ∨ J = e.B) ∧ x ∈ SliceFault N J a b (testBand B r z) (A*beta r) (ξ*beta r) v

end
end Nest

end Coordinates

end Response

end KPZ
