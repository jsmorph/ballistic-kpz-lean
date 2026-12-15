module

public import KPZ.Response.CoarseOutput

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

open scoped Exposure

variable {S : Set ℝ} {N : ℝ}

theorem segment_measurable (a b : ℝ) (x : ℤ) (w : List Move) :
    MeasurableSet {y | Segment (read y a b) x w} :=
  (Segment.measurable _ _).preimage ((measurable_pi_apply (a,b)).comp measurable_timeline)

theorem apart_measurable (a b : ℝ) (x : ℤ) (w : List Move) (i : ℤ) (p : List Move) :
    MeasurableSet {y | Apart (read y a b) x w i p} :=
  (Apart.measurable _ _ _ _).preimage ((measurable_pi_apply (a,b)).comp measurable_timeline)

theorem connects_measurable (K : ℝ) (D : Box) (a b : ℝ) (x i : ℤ) :
    MeasurableSet {y | Connects y K D a b x i} := by
  simp only [Connects,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun w => ?_
  rw [Set.ofPred_and]
  exact (segment_measurable _ _ _ _).inter (MeasurableSet.const _)

theorem links_measurable (hS : S.Countable) (F : Frame) (K : ℝ) (x i : ℤ) :
    MeasurableSet {y | Links F S y K x i} := by
  simp only [Links,Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.biInter hS fun a _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
  exact (connects_measurable _ _ _ _ _ _).inter (connects_measurable _ _ _ _ _ _)

theorem witness_measurable (hS : S.Countable) (F : Frame) (K : ℝ) (J : Problem N) (e : Ends) :
    MeasurableSet {y | Witness F S y K J e} := by
  have he (y : Input) : Witness F S y K J e ↔ e.i ∈ J.starts ∧
      Segment (read y 0 F.low) (J.site e.i) e.p ∧ Segment (read y F.top N) e.z e.q ∧
      endpoint e.z e.q ∈ J.stops ∧ J.maximum y ≤ e.base J F + 2*K ∧
      Links F S y K (e.tip J) e.z :=
    ⟨fun h => ⟨h.start,h.front,h.back,h.finish,h.budget,h.links⟩,
      fun ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ => ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩⟩
  simp only [he,Set.ofPred_and]
  exact (MeasurableSet.const _).inter ((segment_measurable _ _ _ _).inter
    ((segment_measurable _ _ _ _).inter ((MeasurableSet.const _).inter
      ((measurableSet_le J.measurable measurable_const).inter (links_measurable hS _ _ _ _)))))

theorem event_measurable (hS : S.Countable) (F : Frame) (K : ℝ) (J P : Problem N) :
    MeasurableSet (Event F S K J P) := by
  simp only [Event,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (witness_measurable hS _ _ _ _).inter ((witness_measurable hS _ _ _ _).inter
      (apart_measurable _ _ _ _ _ _))

theorem trace_measurable (J : Problem N) (u v : ℝ) (i : ℤ) (p w q : List Move) :
    MeasurableSet {y | Trace J y u v i p w q} := by
  have he (y : Input) : Trace J y u v i p w q ↔ i ∈ J.starts ∧
      Segment (read y 0 u) (J.site i) p ∧
      Segment (read y u v) (endpoint (J.site i) p) w ∧
      Segment (read y v N) (endpoint (endpoint (J.site i) p) w) q ∧
      endpoint (endpoint (endpoint (J.site i) p) w) q ∈ J.stops :=
    ⟨fun h => ⟨h.start,h.front,h.middle,h.back,h.finish⟩,
      fun ⟨h₁,h₂,h₃,h₄,h₅⟩ => ⟨h₁,h₂,h₃,h₄,h₅⟩⟩
  simp only [he,Set.ofPred_and]
  exact (MeasurableSet.const _).inter ((segment_measurable _ _ _ _).inter
    ((segment_measurable _ _ _ _).inter
      ((segment_measurable _ _ _ _).inter (MeasurableSet.const _))))

theorem near_measurable (J : Problem N) (K : ℝ) (i : ℤ) (p : List Move) :
    MeasurableSet {y | J.Near y K i p} := by
  simp only [Problem.Near,Problem.Admits,Set.ofPred_and]
  exact ((MeasurableSet.const _).inter
    ((segment_measurable _ _ _ _).inter (MeasurableSet.const _))).inter
      (measurableSet_le J.measurable measurable_const)

theorem survives_measurable (a K : ℝ) (J P : Problem N) :
    MeasurableSet {y | Survives a K J P y} := by
  simp only [Survives,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        (segment_measurable _ _ _ _).inter ((segment_measurable _ _ _ _).inter
          ((near_measurable _ _ _ _).inter ((near_measurable _ _ _ _).inter
            (apart_measurable _ _ _ _ _ _))))

theorem confined_measurable (F : Frame) (K : ℝ) (J : Problem N) :
    MeasurableSet {y | Confined F K J y} := by
  simp only [Confined,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      (trace_measurable _ _ _ _ _ _ _).inter
        ((near_measurable _ _ _ _).inter (MeasurableSet.const _))

theorem required_measurable (F : Frame) (K : ℝ) (J : Problem N) :
    MeasurableSet {y | Required F K J y} := by
  simp only [Required,imp_iff_or_not,Set.ofPred_forall,Set.ofPred_or]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      ((MeasurableSet.const _).union (near_measurable _ _ _ _).compl).union
        (trace_measurable _ _ _ _ _ _ _).compl

theorem output_measurable (F : Frame) (K : ℝ) (J P : Problem N) :
    MeasurableSet (Output F K J P) := by
  simp only [Output,Stops,Set.ofPred_and]
  exact ((survives_measurable _ _ _ _).inter (survives_measurable _ _ _ _).compl).inter
    ((confined_measurable _ _ _).inter (required_measurable _ _ _))

end Coarse

end Coordinates

end Response

end
end KPZ
