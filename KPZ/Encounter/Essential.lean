module

public import KPZ.Response.AnnulusMotion

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

/-- A bound uniform over countable sets of cuts supplies one exceptional
event covering the failures at each fixed cut, modulo null sets. -/
theorem essential_union {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ι → Set Ω} {b : ℝ} (hm : ∀ i, MeasurableSet (E i))
    (hb : ∀ S : Set ι, S.Countable → μ.real (⋃ i ∈ S, E i) ≤ b) :
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ b ∧ ∀ i, E i ≤ᵐ[μ] F := by
  let U := fun S : Set ι => ⋃ i ∈ S, E i
  let V := {t : ℝ | ∃ S : Set ι, S.Countable ∧ μ.real (U S) = t}
  have hn : V.Nonempty := ⟨_,∅,Set.countable_empty,rfl⟩
  have hu : BddAbove V := ⟨b,by rintro _ ⟨S,hS,rfl⟩; exact hb S hS⟩
  obtain ⟨v,_,hv,h⟩ := exists_seq_tendsto_sSup hn hu
  choose S hS hs using h
  let T := ⋃ n, S n
  have ht : T.Countable := Set.countable_iUnion hS
  have ht' : MeasurableSet (U T) := MeasurableSet.biUnion ht (fun i _ => hm i)
  have hv' : sSup V ≤ μ.real (U T) := by
    apply le_of_tendsto hv
    filter_upwards with n
    rw [← hs]
    exact measureReal_mono (Set.iUnion₂_mono' fun i hi =>
      ⟨i,Set.mem_iUnion.mpr ⟨n,hi⟩,Set.Subset.rfl⟩) (measure_ne_top _ _)
  refine ⟨U T,ht',hb T ht,?_⟩
  intro i
  rw [ae_subset,← measureReal_eq_zero_iff,measureReal_sdiff' ht' (measure_ne_top _ _) (measure_ne_top _ _)]
  have hh : μ.real (E i ∪ U T) ≤ sSup V := le_csSup hu
    ⟨insert i T,ht.insert _,by simp [U]⟩
  exact sub_eq_zero.mpr (le_antisymm (hh.trans hv') (measureReal_mono Set.subset_union_right))

end
end KPZ.Encounter
