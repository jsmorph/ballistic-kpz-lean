module

public import KPZ.Intervals.StationaryCuts

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {a b : ℝ} {J : Finset Interval}

def first (S : Finset ℝ) := if h : S.Nonempty then S.min' h else 0

theorem first_le (S : Finset ℝ) : ∀ t ∈ S, first S ≤ t := by
  intro t h
  have hS : S.Nonempty := ⟨t,h⟩
  simpa [first,hS] using S.min'_le t h

def jointMarginal (π : ProbabilityMeasure Profile) (J : Finset Interval) :=
  sampleLaw π (first (endpoints J)) J

instance (π : ProbabilityMeasure Profile) (J : Finset Interval) :
    IsProbabilityMeasure (jointMarginal π J) := by
  unfold jointMarginal
  infer_instance

theorem jointMarginal_eq (hπ : StationarySlopes π) (ha : ∀ t ∈ endpoints J, a ≤ t) :
    jointMarginal π J = sampleLaw π a J := by
  rcases le_total (first (endpoints J)) a with h|h
  · exact sample_law_eq hπ h ha
  · exact (sample_law_eq hπ h (first_le _)).symm

theorem joint_projective (hπ : StationarySlopes π) :
    IsProjectiveMeasureFamily (α := fun _ : Interval => Profile × Slice) (jointMarginal π) := by
  intro J I h
  have hs (t : ℝ) (ht : t ∈ endpoints I) : first (endpoints J) ≤ t :=
    first_le _ _ (endpoints_mono h ht)
  rw [jointMarginal_eq hπ hs,jointMarginal,sampleLaw,sampleLaw,
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ => Profile × Slice) h)
      (J.measurable_restrict.comp (measurable_sample _))]
  rfl

/-- Two-sided law of the slope at each left endpoint together with its slab clocks. -/
def joint (hπ : StationarySlopes π) : Measure Trajectory :=
  projectiveLimit _ (joint_projective hπ)

theorem joint_limit (hπ : StationarySlopes π) :
    IsProjectiveLimit (joint hπ) (jointMarginal π) :=
  isProjectiveLimit_projectiveLimit (joint_projective hπ)

instance (hπ : StationarySlopes π) : IsProbabilityMeasure (joint hπ) :=
  (joint_limit hπ).isProbabilityMeasure

theorem joint_restrict (hπ : StationarySlopes π) (ha : ∀ t ∈ endpoints J, a ≤ t) :
    MeasurePreserving J.restrict (joint hπ) (sampleLaw π a J) :=
  ⟨J.measurable_restrict,(joint_limit hπ J).trans (jointMarginal_eq hπ ha)⟩

def recover (J : Finset Interval) (z : J → Profile × Slice) : Trajectory :=
  fun q => if h : q ∈ J then z ⟨q,h⟩ else (0,empty)

@[fun_prop] theorem measurable_recover (J : Finset Interval) : Measurable (recover J) := by
  apply Measurable.of_eval
  intro q
  by_cases h : q ∈ J
  · simp only [recover,dite_eq_left h]; exact measurable_pi_apply _
  · simp only [recover,dite_eq_right h]; exact measurable_const

theorem joint_map (hπ : StationarySlopes π) (ha : ∀ t ∈ endpoints J, a ≤ t)
    {X : Type*} [MeasurableSpace X] {f : Trajectory → X} (hf : Measurable f)
    (hu : ∀ z w, (∀ q ∈ J, z q = w q) → f z = f w) :
    (joint hπ).map f = (initial π).map (f ∘ sample a) := by
  have he (z : Trajectory) : f (recover J (J.restrict z)) = f z := by
    apply hu
    intro q hq
    simp [recover,hq,Finset.restrict]
  have hm := hf.comp (measurable_recover J)
  have eq := congrArg (Measure.map (f ∘ recover J)) (joint_restrict hπ ha).map_eq
  rw [sampleLaw,Measure.map_map hm J.measurable_restrict,
    Measure.map_map hm (J.measurable_restrict.comp (measurable_sample _))] at eq
  simpa only [Function.comp_def,he] using eq

theorem joint_ae (hπ : StationarySlopes π) (ha : ∀ t ∈ endpoints J, a ≤ t)
    {P : Trajectory → Prop} (hm : MeasurableSet {z | P z})
    (hu : ∀ z w, (∀ q ∈ J, z q = w q) → P z = P w)
    (hp : ∀ᵐ p ∂initial π, P (sample a p)) :
    ∀ᵐ z ∂joint hπ, P z := by
  let f := recover J ∘ (J.restrict (π := fun _ => Profile × Slice))
  have hf : Measurable f := (measurable_recover J).comp J.measurable_restrict
  have he (z : Trajectory) : P (f z) = P z := by
    apply hu
    intro q hq
    simp [f,recover,hq,Finset.restrict]
  have hu' : ∀ z w : Trajectory, (∀ q ∈ J,z q = w q) → f z = f w :=
    fun _ _ e => congrArg (recover J) (funext fun q => e _ q.property)
  have h : ∀ᵐ z ∂(joint hπ).map f, P z := by
    rw [joint_map hπ ha hf hu',ae_map_iff (hf.comp (measurable_sample _)).aemeasurable hm]
    simpa only [Function.comp_apply,he] using hp
  rw [ae_map_iff hf.aemeasurable hm] at h
  simpa only [he] using h

end
end KPZ.Intervals
