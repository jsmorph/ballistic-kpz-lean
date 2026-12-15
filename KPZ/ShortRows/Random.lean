module

public import KPZ.ShortRows.Sampler
public import KPZ.Response.RelativeChange
public import KPZ.IndependentProducts

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates

namespace Random

variable {Z X Y : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype Z] [MeasurableSingletonClass Z] [Nonempty Z] {μ : Measure X} {ν : Measure Y}

def uniform (Z : Type) [MeasurableSpace Z] [Fintype Z] : Measure Z :=
  (Fintype.card Z : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (uniform Z) := by
  constructor
  simp only [uniform,smul_apply,smul_eq_mul,Measure.count_univ,
    ENat.card_eq_coe_fintype_card,ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

omit [Nonempty Z] in
theorem singleton (z : Z) : uniform Z {z} = (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  simp [uniform]

theorem chance [IsProbabilityMeasure μ] {G : Set X} (hg : MeasurableSet G) {E : Set (X × Z)}
    (hs : ∀ᵐ x ∂μ, x ∈ G → ∃ z, (x,z) ∈ E) :
    (Fintype.card Z : ℝ)⁻¹ * μ.real G ≤ (μ.prod (uniform Z)).real E := by
  let U := toMeasurable (μ.prod (uniform Z)) E
  have hm : MeasurableSet U := measurableSet_toMeasurable _ _
  have h : (Fintype.card Z : ℝ≥0∞)⁻¹ * μ G ≤ (μ.prod (uniform Z)) U := by
    rw [Measure.prod_apply hm,← lintegral_indicator_const hg]
    apply lintegral_mono_ae
    filter_upwards [hs] with x hx
    by_cases h : x ∈ G
    · obtain ⟨z,hz⟩ := hx h
      rw [Set.indicator_of_mem h,← singleton z]
      exact measure_mono (Set.singleton_subset_iff.mpr (subset_toMeasurable _ _ hz))
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  rw [show (μ.prod (uniform Z)) U = (μ.prod (uniform Z)) E from measure_toMeasurable _] at h
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,Measure.real] using ht

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (f : Z → X × Y → X)

def mix (p : X × Y × Z) := f p.2.2 (p.1,p.2.1)

omit [Nonempty Z] in
theorem measurable (hm : ∀ z, Measurable (f z)) : Measurable (mix f) := by
  have h : Measurable (fun p : (X × Y) × Z => f p.2 p.1) :=
    measurable_from_prod_countable_left hm
  exact h.comp MeasurableEquiv.prodAssoc.symm.measurable

theorem density (hm : ∀ z, Measurable (f z))
    (hd : ∀ z, (μ.prod ν).map (f z) ≤ ENNReal.ofReal C • μ) :
    (μ.prod (ν.prod (uniform Z))).map (mix f) ≤ ENNReal.ofReal C • μ := by
  have hp := measurePreserving_prodAssoc μ ν (uniform Z)
  apply Measure.le_iff.mpr
  intro E hE
  have ht := (hE.preimage (measurable f hm)).preimage hp.measurable
  rw [Measure.map_apply (measurable f hm) hE,
    ← hp.measure_preimage (hE.preimage (measurable f hm)).nullMeasurableSet,Measure.prod_apply_symm ht]
  refine (lintegral_mono (g := fun _ => (ENNReal.ofReal C • μ) E) ?_).trans_eq ?_
  · intro z
    have hz := hd z E
    rw [Measure.map_apply (hm z) hE] at hz
    exact hz
  · simp

end Random

end
end KPZ.ShortRows
