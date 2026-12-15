module

public import KPZ.Matching.Cuts

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open Intervals

namespace RandomCuts

variable {S : Set ℝ} {N : ℝ≥0} {a b c : Center → ℝ}

theorem row (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p : Sample => read p.2 (a p.1) (b p.1)) :=
  read_measurable measurable_snd (ha.comp measurable_fst) (hb.comp measurable_fst)

theorem empty_ae (N : ℝ≥0) (ha : Measurable a) :
    ∀ᵐ p ∂markedLaw N, read p.2 (a p.1) (a p.1) = empty := by
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (row ha ha) measurable_const)).mpr (ae_of_all _ fun u => ?_)
  exact timeline_law.quasiMeasurePreserving.ae (inactive (le_refl (a u)))

theorem append_ae (N : ℝ≥0) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    ∀ᵐ p ∂markedLaw N, a p.1 ≤ b p.1 → b p.1 ≤ c p.1 →
      read p.2 (a p.1) (c p.1) =
        KPZ.join (read p.2 (a p.1) (b p.1),read p.2 (b p.1) (c p.1)) := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun u => ?_)
  · simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurableSet_le ha hb).preimage measurable_fst).compl.union
      (((measurableSet_le hb hc).preimage measurable_fst).compl.union
      (measurableSet_eq_fun (row ha hc) (measurable_join.comp
        ((row ha hb).prodMk (row hb hc)))))
  · exact ae_all_iff.mpr fun h₁ : a u ≤ b u => ae_all_iff.mpr fun h₂ : b u ≤ c u =>
      timeline_law.quasiMeasurePreserving.ae (concat h₁ h₂)

theorem depth_ae (N : ℝ≥0) (ha : Measurable a) (hb : Measurable b) :
    ∀ᵐ p ∂markedLaw N, ∀ x, FiniteDepth (read p.2 (a p.1) (b p.1)) x := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun u =>
    (read_law (a u) (b u)).quasiMeasurePreserving.ae (finite_depth _))
  simp only [FiniteDepth,Set.ofPred_exists,Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun B => ?_
  exact MeasurableSet.of_discrete.preimage (t := {w | depth w x ≤ n})
    ((measurable_pi_apply B).comp (row ha hb))

theorem isolated_ae (N : ℝ≥0) (ha : Measurable a) (hb : Measurable b) :
    ∀ᵐ p ∂markedLaw N, ∀ B : Box, ∃ m : ℕ, 0 < m ∧
      Range.Isolated (duration (a p.1) (b p.1)) m B (timeShift (a p.1) (timeline p.2)) := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun u =>
    ((timeShift_law (a u)).comp timeline_law).quasiMeasurePreserving.ae
      (Range.isolated (duration (a u) (b u))))
  simp only [Range.Isolated,Set.ofPred_exists,Set.ofPred_forall,Set.ofPred_and]
  refine MeasurableSet.iInter fun B => MeasurableSet.iUnion fun m =>
    (MeasurableSet.const _).inter (MeasurableSet.iInter fun j => ?_)
  have h := (measurable_pi_apply B).comp (row (measurable_subcut ha hb m j.val)
    (measurable_subcut ha hb m (j.val+1)))
  exact MeasurableSet.of_discrete.preimage (t := {w : History | w.length ≤ 1}) h

end RandomCuts

end
end KPZ.Matching
