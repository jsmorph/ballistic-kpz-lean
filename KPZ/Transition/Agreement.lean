module

public import KPZ.Flat.Composition

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

def Agreement (σ : LineLaw) (P Q : FieldLaw) (τ : Time) :=
  IdentDistrib (Flat.along τ) (Flat.along τ) (σ.prod P : Measure Pair) (σ.prod Q : Measure Pair)

end KPZ.Transition
