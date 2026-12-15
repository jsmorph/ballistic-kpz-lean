module

public import KPZ.NestTests.Detect

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {V W : Set Tile} {A B : Set Input} {ε : ℝ}

theorem Rare.subset {τ : ℝ≥0∞} (h : Rare V A τ) (hVW : V ⊆ W)
    (hm : MeasurableSet B) (hs : B ⊆ A) : Rare W B τ := by
  refine ⟨hm,?_⟩
  intro U hU hd
  exact (measure_mono (Set.inter_subset_inter_right _ hs)).trans
    (h.bound hU (hd.mono (Set.compl_subset_compl.mpr hVW)))

theorem Rare.union (he : 0 ≤ ε) (h : Rare W A (ENNReal.ofReal ε))
    (h' : Rare W B (ENNReal.ofReal ε)) : Rare W (A ∪ B) (ENNReal.ofReal (ε+ε)) := by
  refine ⟨h.measurable.union h'.measurable,?_⟩
  intro U hU hd
  rw [Set.inter_union_distrib_left, ENNReal.ofReal_add he he, add_mul]
  exact (measure_union_le _ _).trans (add_le_add (h.bound hU hd) (h'.bound hU hd))

theorem Rare.biUnion {ι : Type*} {s : Finset ι} {E : ι → Set Input}
    (h : ∀ i ∈ s, Rare W (E i) (ENNReal.ofReal ε)) :
    Rare W (⋃ i ∈ s, E i) (ENNReal.ofReal (s.card*ε)) := by
  refine ⟨MeasurableSet.biUnion (Finset.countable_toSet s) (fun i hi => (h i hi).measurable),?_⟩
  intro U hU hd
  simp_rw [Set.inter_iUnion]
  apply (measure_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun i hi => (h i hi).bound hU hd)).trans
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, mul_assoc]

end
end KPZ.Response.Coordinates.Nest
