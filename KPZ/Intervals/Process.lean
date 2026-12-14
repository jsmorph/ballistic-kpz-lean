module

public import KPZ.Intervals.Refinement

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def endpoints (J : Finset Interval) := J.image Prod.fst ∪ J.image Prod.snd

theorem endpoints_mono {I J : Finset Interval} (h : I ⊆ J) :
    endpoints I ⊆ endpoints J :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

theorem uses_restrict (J : Finset Interval) :
    Uses (endpoints J) (J.restrict (π := fun _ => Slice)) := by
  intro ρ η h
  funext q
  exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst q.property))
    _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd q.property))

def marginal (J : Finset Interval) : Measure (J → Slice) :=
  (finiteLaw (endpoints J)).map J.restrict

instance (J : Finset Interval) : IsProbabilityMeasure (marginal J) :=
  (Measure.isProbabilityMeasure_map_iff J.measurable_restrict.aemeasurable).mpr inferInstance

theorem projective : IsProjectiveMeasureFamily (α := fun _ : Interval => Slice) marginal := by
  intro J I h
  rw [marginal,marginal,Measure.map_map (Finset.measurable_restrict₂ (X := fun _ => Slice) h)
    J.measurable_restrict]
  exact ((refine_same (endpoints_mono h)).map I.measurable_restrict (uses_restrict I)).symm

def process : Measure Timeline := projectiveLimit _ projective

theorem process_projective : IsProjectiveLimit process marginal :=
  isProjectiveLimit_projectiveLimit projective

instance : IsProbabilityMeasure process := process_projective.isProbabilityMeasure

theorem process_marginal {J : Finset Interval} {S : Finset ℝ} (h : endpoints J ⊆ S) :
    process.map J.restrict = (finiteLaw S).map J.restrict := by
  rw [process_projective J,marginal]
  exact ((refine_same h).map J.measurable_restrict (uses_restrict J)).symm

def fill (J : Finset Interval) (ω : J → Slice) : Timeline :=
  fun q => if h : q ∈ J then ω ⟨q,h⟩ else empty

@[fun_prop] theorem measurable_fill (J : Finset Interval) : Measurable (fill J) := by
  apply Measurable.of_eval
  intro q
  by_cases h : q ∈ J
  · simp only [fill,dite_eq_left h]; exact measurable_pi_apply _
  · simp only [fill,dite_eq_right h]; exact measurable_const

theorem process_same (S : Finset ℝ) : Same S process (finiteLaw S) := by
  intro f hf hu
  let J := S ×ˢ S
  have hJ : endpoints J ⊆ S := by
    rw [endpoints]
    apply Finset.union_subset
    · exact Finset.image_subset_iff.mpr fun _ h => (Finset.mem_product.mp h).1
    · exact Finset.image_subset_iff.mpr fun _ h => (Finset.mem_product.mp h).2
  have he (ρ : Timeline) : f (fill J (J.restrict ρ)) = f ρ := by
    apply hu
    intro a ha b hb
    have hab : (a,b) ∈ J := Finset.mem_product.mpr ⟨ha,hb⟩
    simp [fill,hab,Finset.restrict]
  have hg : Measurable (fun ω => f (fill J ω)) := hf.comp (measurable_fill _)
  have hp := congrArg (fun μ => ∫⁻ ω, f (fill J ω) ∂μ) (process_marginal hJ)
  simpa only [lintegral_map hg (J.measurable_restrict (X := fun _ => Slice)),he] using hp

theorem process_partition {l : List ℝ} (hl : l.SortedLT) :
    Same l.toFinset process (partition l) := by
  have h := process_same l.toFinset
  rwa [finiteLaw,(Finset.sortedLT_sort _).eq_of_mem_iff hl (by simp)] at h

end
end KPZ.Intervals
