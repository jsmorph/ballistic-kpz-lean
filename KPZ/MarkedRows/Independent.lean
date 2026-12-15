module

public import KPZ.MarkedRows.Partition

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Real

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {Y : Ω → Table n} {u b δ : ℝ}

structure Rare (μ : Measure Ω) (Y : Ω → Table n) (u δ : ℝ) : Prop where
  measurable : Measurable Y
  prob : ∀ i x, μ.real {ω | u < Y ω i x} ≤ δ
  independent : iIndepFun (fun i ω => Y ω i) μ

theorem Rare.rest {Y : Ω → Table (n+1)} (h : Rare μ Y u δ) :
    Rare μ (tail ∘ Y) u δ :=
  ⟨measurable_tail.comp h.measurable,fun i => h.prob i.succ,
    h.independent.precomp (Fin.succ_injective n)⟩

theorem Rare.split {Y : Ω → Table (n+1)} (h : Rare μ Y u δ) :
    IndepFun (fun ω => Y ω 0) (tail ∘ Y) μ := by
  let S : Set (Fin (n+1)) := {0}
  let T := Set.range (@Fin.succ n)
  have hd : Disjoint S T := Set.disjoint_singleton_left.mpr
    (by rintro ⟨i,hi⟩;exact i.succ_ne_zero hi)
  have hi := h.independent.indepFun_set S T hd
    (fun i => (measurable_pi_apply i).comp h.measurable)
  exact hi.comp (measurable_pi_apply (⟨0,rfl⟩ : S))
    (measurable_pi_iff.mpr fun i : Fin n => measurable_pi_apply (⟨i.succ,i,rfl⟩ : T))

theorem Rare.factor {Y : Ω → Table (n+1)} (h : Rare μ Y u δ) (b : ℝ) (x : ℤ) :
    IndepFun (fun ω => hit u (Y ω 0 x)) (fun ω => partition u b (tail (Y ω)) x) μ :=
  h.split.comp ((measurable_hit u).comp (measurable_pi_apply x))
    (measurable_partition _ _ _ _)

theorem Rare.hit_measurable (h : Rare μ Y u δ) (i : Fin n) (x : ℤ) :
    Measurable (fun ω => hit u (Y ω i x)) :=
  (measurable_hit u).comp ((measurable_pi_apply x).comp ((measurable_pi_apply i).comp h.measurable))

theorem Rare.hit_integrable [IsProbabilityMeasure μ] (h : Rare μ Y u δ) (i : Fin n) (x : ℤ) :
    Integrable (fun ω => hit u (Y ω i x)) μ := by
  apply Integrable.of_bound (h.hit_measurable i x).aestronglyMeasurable 1
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (hit_mem _ _).1]
  exact (hit_mem _ _).2

theorem Rare.hit_mean (h : Rare μ Y u δ) (i : Fin n) (x : ℤ) :
    (∫ ω, hit u (Y ω i x) ∂μ) ≤ δ := by
  have hs : MeasurableSet {ω | u < Y ω i x} := measurableSet_lt measurable_const
    ((measurable_pi_apply x).comp ((measurable_pi_apply i).comp h.measurable))
  exact (integral_indicator_one (μ := μ) hs).trans_le (h.prob _ _)

theorem Rare.partition_measurable (h : Rare μ Y u δ) (b : ℝ) (x : ℤ) :
    Measurable (fun ω => partition u b (Y ω) x) :=
  (measurable_partition _ _ _ _).comp h.measurable

end
end KPZ.MarkedRows
