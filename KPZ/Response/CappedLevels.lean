module

public import KPZ.Response.CappedPanels

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

variable {ι : Type} [Fintype ι]

private theorem bin_sum (μ : Measure (ι → History)) [IsProbabilityMeasure μ]
    (f : (ι → History) → ℤ) :
    (∑' i : ℤ, μ {x | f x = i}) ≤ 1 := by
  rw [← measure_iUnion _ (fun _ => MeasurableSet.of_discrete)]
  · exact prob_le_one
  intro i j hij
  exact Set.disjoint_left.mpr fun _ (hi : f _ = i) (hj : f _ = j) => hij (hi.symm.trans hj)

private theorem bin_bound (μ : Measure (ι → History)) [IsProbabilityMeasure μ]
    (f : (ι → History) → ℤ) {i : ℤ} {C : Set (ι → History)}
    {D : Set ((ι → History) × (ι → History))} {c : ℝ≥0∞}
    (h : ∀ x ∈ C, (∃ y, (x,y) ∈ D) →
      (i ≤ f x ∧ f x < i+2) ∧ μ {y | (x,y) ∈ D} ≤ c) :
    (μ.prod μ) (Prod.fst ⁻¹' C ∩ D) ≤ c * (μ {x | f x = i} + μ {x | f x - 1 = i}) := by
  classical
  let E := {x | f x = i} ∪ {x | f x - 1 = i}
  rw [Measure.prod_apply .of_discrete]
  apply le_trans _ (mul_le_mul_right (measure_union_le _ _) c)
  rw [← lintegral_indicator_const (show MeasurableSet E from .of_discrete)]
  refine lintegral_mono fun x => ?_
  by_cases h' : ∃ y, x ∈ C ∧ (x,y) ∈ D
  · obtain ⟨y,hx,hy⟩ := h'
    obtain ⟨⟨h₁,h₂⟩,hm⟩ := h x hx ⟨y,hy⟩
    have he : x ∈ E := show f x = i ∨ f x - 1 = i by omega
    rw [Set.indicator_of_mem he]
    refine le_trans (measure_mono ?_) hm
    exact fun _ h => h.2
  have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' C ∩ D) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y hy => h' ⟨y,hy⟩
  rw [he,measure_empty]
  exact zero_le

/-- If the score of the first witness is within two bins of the cap,
the independent estimate on the second witness loses at most a factor two
when we sum over the possible levels. -/
theorem levels (B : Box) {s : ℝ≥0} (hs : 0 < s)
    (C : ℤ → Set (ι → History)) (D : ℤ → Set ((ι → History) × (ι → History)))
    (f : (ι → History) → ℤ) {c : ℝ≥0∞}
    (hc : ∀ i, Lower (C i)) (hd : ∀ i, Upper (D i))
    (h : ∀ i, ∀ x ∈ C i, (∃ y, (x,y) ∈ D i) →
      (i ≤ f x ∧ f x < i+2) ∧ panelLaw B (fun _ => s) {y | (x,y) ∈ D i} ≤ c) :
    panelLaw B (fun _ => s) (⋃ i, C i ∩ disjoint (D i)) ≤ c * 2 := by
  let μ := panelLaw B (fun _ : ι => s)
  apply (measure_iUnion_le _).trans
  apply le_trans (tsum_le_tsum fun i =>
    (constant_bound (hc i) (hd i) B hs).trans (bin_bound μ f (h i)))
  rw [ENNReal.tsum_mul_left,tsum_add]
  have hh := add_le_add (bin_sum μ f) (bin_sum μ fun x => f x - 1)
  rw [one_add_one_eq_two] at hh
  exact mul_le_mul_right hh _

end Cylinder

end Coordinates

end Response

end
end KPZ
