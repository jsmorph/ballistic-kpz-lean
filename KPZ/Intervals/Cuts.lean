module

public import KPZ.Clocks

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

abbrev Interval := ℝ × ℝ
abbrev Timeline := Interval → Slice

def duration (s t : ℝ) : ℝ≥0 := (t-s).toNNReal
def empty : Slice := fun _ => []
def blank : Timeline := fun _ => empty

theorem duration_add {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    duration s t + duration t u = duration s u := by
  unfold duration
  rw [← Real.toNNReal_add (sub_nonneg.mpr hst) (sub_nonneg.mpr htu),sub_add_sub_cancel']

@[simp] theorem join_empty (ω : Slice) : join (ω, empty) = ω := by
  funext B
  simp [join, empty]

@[simp] theorem empty_join (ω : Slice) : join (empty, ω) = ω := rfl

theorem join_assoc (ω η ξ : Slice) :
    join (ω,join (η,ξ)) = join (join (ω,η),ξ) := by
  funext B
  simp [join]

@[fun_prop] theorem measurable_join : Measurable join := (join_clocks 0 0).measurable
@[fun_prop] theorem measurable_reverse : Measurable reverse := (reverse_clocks 0).measurable

/-- Add one slab to every interval containing it, ahead of the later slabs. -/
def attach (s t : ℝ) (ω : Slice) (ρ : Timeline) : Timeline := fun q =>
  if q.1 ≤ s ∧ t ≤ q.2 then join (ω,ρ q) else ρ q

@[fun_prop] theorem measurable_attach (s t : ℝ) :
    Measurable (fun p : Slice × Timeline => attach s t p.1 p.2) := by
  apply Measurable.of_eval
  intro q
  by_cases h : q.1 ≤ s ∧ t ≤ q.2 <;> simp only [attach,h,ite_false] <;> fun_prop

def step (s t : ℝ) (μ : Measure Timeline) : Measure Timeline :=
  ((clocks (duration s t)).prod μ).map (fun p => attach s t p.1 p.2)

instance (s t : ℝ) (μ : Measure Timeline) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (step s t μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_attach s t).aemeasurable).mpr inferInstance

def fromCut (s : ℝ) : List ℝ → Measure Timeline
  | [] => Measure.dirac blank
  | t::l => step s t (fromCut t l)

instance (s : ℝ) (l : List ℝ) : IsProbabilityMeasure (fromCut s l) := by
  induction l generalizing s with
  | nil => rw [fromCut]; infer_instance
  | cons t l ih =>
    have := ih t
    rw [fromCut]
    infer_instance

def partition : List ℝ → Measure Timeline
  | [] => Measure.dirac blank
  | s::l => fromCut s l

instance (l : List ℝ) : IsProbabilityMeasure (partition l) := by
  cases l <;> rw [partition] <;> infer_instance

def finiteLaw (S : Finset ℝ) := partition (S.sort (· ≤ ·))

instance (S : Finset ℝ) : IsProbabilityMeasure (finiteLaw S) := by
  unfold finiteLaw
  infer_instance

theorem step_integral (s t : ℝ) (μ : Measure Timeline) [IsProbabilityMeasure μ]
    {F : Timeline → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ρ, F ρ ∂step s t μ = ∫⁻ ω, ∫⁻ ρ, F (attach s t ω ρ) ∂μ ∂clocks (duration s t) := by
  rw [step,lintegral_map hF (measurable_attach _ _)]
  exact lintegral_prod _ (hF.comp (measurable_attach s t)).aemeasurable

def Uses {X : Type*} (S : Finset ℝ) (f : Timeline → X) : Prop :=
  ∀ ρ η, (∀ a ∈ S, ∀ b ∈ S, ρ (a,b) = η (a,b)) → f ρ = f η

def Same (S : Finset ℝ) (μ ν : Measure Timeline) : Prop :=
  ∀ F : Timeline → ℝ≥0∞, Measurable F → Uses S F →
    ∫⁻ ρ, F ρ ∂μ = ∫⁻ ρ, F ρ ∂ν

variable {S T : Finset ℝ} {μ ν ξ : Measure Timeline}

theorem Same.refl (S : Finset ℝ) (μ : Measure Timeline) : Same S μ μ :=
  fun _ _ _ => rfl

theorem Same.trans (h : Same S μ ν) (g : Same S ν ξ) : Same S μ ξ :=
  fun _ hf hs => (h _ hf hs).trans (g _ hf hs)

theorem Same.mono (h : Same T μ ν) (hs : S ⊆ T) : Same S μ ν := by
  intro f hf hu
  apply h _ hf
  exact fun ρ η he => hu ρ η fun a ha b hb => he a (hs ha) b (hs hb)

theorem Same.map {X : Type*} [MeasurableSpace X] (h : Same S μ ν) {f : Timeline → X}
    (hf : Measurable f) (hu : Uses S f) : μ.map f = ν.map f := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf, lintegral_map hg hf]
  exact h _ (hg.comp hf) (fun ρ η he => congrArg g (hu ρ η he))

end
end KPZ.Intervals
