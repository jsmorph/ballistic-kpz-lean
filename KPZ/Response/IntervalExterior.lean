module

public import KPZ.Response.FreeSegment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {a b u v : ℝ} {A : Set Timeline} {E : Set Slice}

private theorem restrict_future (hab : a < b) (hE : MeasurableSet E) :
    (process.restrict {ρ | ρ (a,b) ∈ E}).map (future b) =
      clocks (duration a b) E • process.map (future b) := by
  let P := fun J : Finset Interval =>
    ((process.restrict {ρ | ρ (a,b) ∈ E}).map (future b)).map J.restrict
  have (J : Finset Interval) : IsFiniteMeasure (P J) := by unfold P; infer_instance
  refine IsProjectiveLimit.unique (show IsProjectiveLimit _ P from fun _ => rfl) ?_
  intro J
  let f := J.restrict ∘ future b
  have hf : Measurable f := J.measurable_restrict.comp (measurable_future _)
  have hu : Intervals.Uses (endpoints (J.image (clip b))) f := by
    intro ρ η he
    funext q
    exact congrFun (uses_restrict _ ρ η he) ⟨clip b q.val,Finset.mem_image_of_mem _ q.property⟩
  have ht : ∀ t ∈ endpoints (J.image (clip b)), b ≤ t := by
    apply endpoints_lower
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨le_max_left _ _,le_max_left _ _⟩
  have hj := future_joint hab hf hu ht
  dsimp only [P]
  rw [Measure.map_smul _ J.measurable_restrict.aemeasurable,
    Measure.map_map J.measurable_restrict (measurable_future _),
    Measure.map_map J.measurable_restrict (measurable_future _)]
  apply Measure.ext
  intro R hr
  have : IsProbabilityMeasure (process.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have he := hj.measure_preimage (hE.prod hr).nullMeasurableSet
  rw [Measure.prod_prod] at he
  rw [smul_apply,Measure.map_apply (μ := process.restrict _) hf hr,Measure.restrict_apply (hr.preimage hf),
    Set.inter_comm]
  exact he.symm

theorem independent_future (hab : a < b) :
    IndepFun (fun ρ : Timeline => ρ (a,b)) (future b) process := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro E A hE hA
  have he := congrArg (fun μ : Measure Timeline => μ A) (restrict_future hab hE)
  change (_ : Measure Timeline) A = (_ : Measure Timeline) A at he
  rw [Measure.map_apply (measurable_future _) hA,Measure.restrict_apply
    (hA.preimage (measurable_future _)),Set.inter_comm,smul_apply,
    Measure.map_apply (measurable_future _) hA] at he
  rw [(clock_law a b).measure_preimage hE.nullMeasurableSet]
  exact he

def InBand (u v : ℝ) (A : Set Timeline) :=
  ∀ ⦃ρ σ : Timeline⦄, (∀ a ∈ Set.Icc u v, ∀ b ∈ Set.Icc u v, ρ (a,b) = σ (a,b)) →
    (ρ ∈ A ↔ σ ∈ A)

theorem InBand.back (h : InBand u v A) : InBand (-v) (-u) (backwards ⁻¹' A) := by
  intro ρ σ he
  apply h
  intro c hc d hd
  exact congrArg reverse (he _ ⟨neg_le_neg hd.2,neg_le_neg hd.1⟩ _
    ⟨neg_le_neg hc.2,neg_le_neg hc.1⟩)

theorem InBand.left (h : InBand u v A) (hm : MeasurableSet A) (hab : a < b) (hb : b ≤ u)
    (hE : MeasurableSet E) :
    process ({ρ | ρ (a,b) ∈ E} ∩ A) = process {ρ | ρ (a,b) ∈ E} * process A := by
  have he : future b ⁻¹' A = A := by
    ext ρ
    apply h
    intro c hc d hd
    exact congrArg ρ (clip_eq (q := (c,d)) (hb.trans hc.1) (hb.trans hd.1))
  have hi := (independent_future hab).measure_inter_preimage_eq_mul E A hE hm
  rw [he] at hi
  exact hi

theorem InBand.right (h : InBand u v A) (hm : MeasurableSet A) (hab : a < b) (ha : v ≤ a)
    (hE : MeasurableSet E) :
    process ({ρ | ρ (a,b) ∈ E} ∩ A) = process {ρ | ρ (a,b) ∈ E} * process A := by
  have he : MeasurableSet {ρ : Timeline | ρ (a,b) ∈ E} := hE.preimage (measurable_pi_apply _)
  have hi := h.back.left (hm.preimage backwards_law.measurable)
    (neg_lt_neg hab) (neg_le_neg ha) (hE.preimage measurable_reverse)
  rw [← backwards_law.measure_preimage (he.inter hm).nullMeasurableSet,
    ← backwards_law.measure_preimage he.nullMeasurableSet,
    ← backwards_law.measure_preimage hm.nullMeasurableSet,Set.preimage_inter]
  exact hi

end Coordinates

end Response

end
end KPZ
