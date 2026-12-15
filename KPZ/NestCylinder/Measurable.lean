module

public import KPZ.NestCylinder.Basic
public import KPZ.Response.CoarseMeasurable

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Coarse
open scoped Exposure

theorem part_measurable (a b N : ℝ) (i : ℤ) (v : List Move) (x : ℤ) (f : List Move) :
    MeasurableSet {y | Coarse.Part y 0 a b N i v x f} := by
  simp only [Coarse.Part,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (MeasurableSet.const _).inter ((segment_measurable _ _ _ _).inter
      ((MeasurableSet.const _).inter ((segment_measurable _ _ _ _).inter
        (segment_measurable _ _ _ _))))

theorem slice_measurable (N : ℝ≥0) (J : Prizes) (a b : ℝ) (B : Box) (A L : ℝ)
    (u : Option ℝ) : MeasurableSet (SliceFault N J a b B A L u) := by
  simp only [SliceFault,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun w =>
    MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun f =>
    MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun g =>
      (near_measurable _ _ _ _).inter ((near_measurable _ _ _ _).inter
        ((part_measurable _ _ _ _ _ _ _).inter ((part_measurable _ _ _ _ _ _ _).inter
          ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
            ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)))))))
  cases u with
  | none => exact apart_measurable _ _ _ _ _ _
  | some _ => exact MeasurableSet.const _

end
end Nest

end Coordinates

end Response

end KPZ
