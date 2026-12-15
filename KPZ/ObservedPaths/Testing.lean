module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import KPZ.ObservedPaths.Cylinders

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open scoped symmDiff

private theorem cover {X : Type*} [MeasurableSpace X] (μ : Measure X) (s t : Set X) :
    μ s ≤ μ t + μ (s ∆ t) := by
  refine (measure_mono (show s ⊆ t ∪ (s ∆ t) from ?_)).trans (measure_union_le _ _)
  intro x hx
  by_cases ht : x ∈ t
  · exact Or.inl ht
  exact Or.inr (Or.inl ⟨hx,ht⟩)

theorem extend (μ ν : Measure (Observation N)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ≥0∞} (hc : c ≤ 1)
    (h : ∀ T ∈ measurableCylinders (fun _ : Cut N => Mark), MeasurableSet T → μ T ≤ c * ν T)
    {S : Set (Observation N)} (hS : MeasurableSet S) : μ S ≤ c * ν S := by
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ + ν)
    (isSetAlgebra_measurableCylinders (α := fun _ : Cut N => Mark))
    generateFrom_measurableCylinders.symm
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨T,hT,hδ⟩ := hd.approx S hS (measure_ne_top _ _) ε (by exact_mod_cast hε)
  rw [add_apply,ENNReal.ofReal_coe_nnreal] at hδ
  have hν := cover ν T S
  rw [symmDiff_comm T S] at hν
  calc
    μ S ≤ μ T + μ (S ∆ T) := cover _ _ _
    _ ≤ c * (ν S + ν (S ∆ T)) + μ (S ∆ T) :=
      add_le_add_left ((h _ hT (hd.measurable T hT)).trans (mul_le_mul_right hν c)) _
    _ ≤ c * ν S + (μ (S ∆ T) + ν (S ∆ T)) := by
      rw [mul_add,add_assoc,add_comm (μ _)]
      exact add_le_add_right (add_le_add_left (mul_le_of_le_one_left' hc) _) _
    _ ≤ c * ν S + ε := add_le_add_right hδ.le _

variable {G F : Finset (Cut N)} {L : (G → ℤ) → ℕ → Prop}

theorem testing (J : Prices) {H : Set (Observation N)} (hH : MeasurableSet H)
    (hL : ∀ z, Monotone (L z)) :
    process {ξ | Avoiding J G L ξ ∧ record J N ξ ∈ H} ≤
      process {ξ | Ordinary G L ξ} * process {ξ | record J N ξ ∈ H} := by
  let μ := (process.restrict {ξ | Avoiding J G L ξ}).map (record J N)
  let ν := process.map (record J N)
  have hr := measurable_record J N
  have he (T : Set (Observation N)) (hT : MeasurableSet T) :
      μ T = process {ξ | Avoiding J G L ξ ∧ record J N ξ ∈ T} := by
    rw [Measure.map_apply hr hT,Measure.restrict_apply (hr hT),Set.inter_comm]
    rfl
  rw [← he H hH]
  change μ H ≤ _ * process (record J N ⁻¹' H)
  rw [← Measure.map_apply hr hH]
  apply extend μ ν prob_le_one _ hH
  intro T hT hm
  rw [he T hm,Measure.map_apply hr hm]
  simp only [measurableCylinders,Set.mem_iUnion,Set.mem_singleton_iff] at hT
  obtain ⟨F,S,_,rfl⟩ := hT
  exact cylinders J F S hL

end
end KPZ.ObservedPaths
