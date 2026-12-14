module

public import KPZ.Intervals.Symmetry
public import KPZ.Equilibrium.Theorem

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {a b c : ℝ}

abbrev Trajectory := Interval → Profile × Slice

@[simp] theorem flow_empty (u : Profile) : flow u empty = u := by
  funext x
  exact ciSup_const

@[simp] theorem advance_empty (u : Profile) : advance u empty = u := by
  rw [advance,flow_empty,gradient_pin]

@[simp] theorem rise_empty (u : Profile) (x : ℤ) : rise x u empty = 0 := by
  simp [rise]

theorem clock_regular (a b : ℝ) : ∀ᵐ ρ ∂process, Regular (ρ (a,b)) :=
  (clock_law a b).quasiMeasurePreserving.ae (regular_ae _)

theorem advance_at (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ρ ∂process, ∀ y, advance y (ρ (a,c)) =
      advance (advance y (ρ (a,b))) (ρ (b,c)) := by
  filter_upwards [concat hab hbc,clock_regular a b,clock_regular b c,clock_regular a c]
    with ρ he h1 h2 h3
  rw [he] at h3 ⊢
  exact advance_join h1 h2 h3

theorem rise_at (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ρ ∂process, ∀ x y, rise x y (ρ (a,c)) =
      rise x y (ρ (a,b)) + rise x (advance y (ρ (a,b))) (ρ (b,c)) := by
  filter_upwards [concat hab hbc,clock_regular a b,clock_regular b c,clock_regular a c]
    with ρ he h1 h2 h3
  rw [he] at h3 ⊢
  exact rise_join h1 h2 h3

def initial (π : ProbabilityMeasure Profile) : Measure (Profile × Timeline) :=
  (π : Measure Profile).prod process

instance (π : ProbabilityMeasure Profile) : IsProbabilityMeasure (initial π) := by
  unfold initial
  infer_instance

/-- The state after the first slab is independent of finitely observed future clocks. -/
theorem advance_future (hπ : StationarySlopes π) {X : Type*} [MeasurableSpace X]
    {f : Timeline → X} {S : Finset ℝ}
    (hab : a < b) (hf : Measurable f) (hu : Uses S f) (ht : ∀ t ∈ S, b ≤ t) :
    MeasurePreserving (fun p : Profile × Timeline => (advance p.1 (p.2 (a,b)), f p.2))
      (initial π) ((π : Measure Profile).prod (process.map f)) := by
  have : IsProbabilityMeasure (process.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h1 := (MeasurePreserving.id (π : Measure Profile)).prod (future_joint hab hf hu ht)
  have h2 := (measurePreserving_prodAssoc (π : Measure Profile) (clocks (duration a b))
    (process.map f)).symm _
  have h3 := (hπ.stationary (duration a b)).prod (MeasurePreserving.id (process.map f))
  have h := h3.comp (h2.comp h1)
  have assoc (p : Profile × Slice × X) :
      MeasurableEquiv.prodAssoc.symm p = ((p.1,p.2.1),p.2.2) := rfl
  simpa only [initial,Function.comp_def,assoc,Prod.map,id_eq] using h

def sample (a : ℝ) (p : Profile × Timeline) : Trajectory :=
  fun q => (advance p.1 (p.2 (a,q.1)),p.2 q)

@[fun_prop] theorem measurable_sample (a : ℝ) : Measurable (sample a) := by
  apply Measurable.of_eval
  intro q
  exact (measurable_advance.comp (measurable_fst.prodMk
    ((measurable_pi_apply _).comp measurable_snd))).prodMk
    ((measurable_pi_apply _).comp measurable_snd)

def sampleLaw (π : ProbabilityMeasure Profile) (a : ℝ) (J : Finset Interval) :
    Measure (J → Profile × Slice) := (initial π).map (J.restrict ∘ sample a)

instance (π : ProbabilityMeasure Profile) (a : ℝ) (J : Finset Interval) :
    IsProbabilityMeasure (sampleLaw π a J) :=
  (Measure.isProbabilityMeasure_map_iff
    (J.measurable_restrict.comp (measurable_sample a)).aemeasurable).mpr inferInstance

theorem sample_law_eq (hπ : StationarySlopes π) (hab : a ≤ b) {J : Finset Interval}
    (hb : ∀ t ∈ endpoints J, b ≤ t) :
    sampleLaw π a J = sampleLaw π b J := by
  rcases hab.eq_or_lt with rfl|hab
  · rfl
  let f : Timeline → J → Slice × Slice := fun ρ q => (ρ (b,q.val.1),ρ q.val)
  have hf : Measurable f := by unfold f; fun_prop
  have hu : Uses (insert b (endpoints J)) f := by
    intro ρ η he
    funext q
    exact Prod.ext (he _ (Finset.mem_insert_self _ _) _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.property))))
      (congrFun (uses_restrict J ρ η
        (fun _ hx _ hy => he _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hy))) q)
  have ht : ∀ t ∈ insert b (endpoints J), b ≤ t := by
    intro t h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact le_rfl
    · exact hb t h
  let F : Profile × (J → Slice × Slice) → J → Profile × Slice :=
    fun p q => (advance p.1 (p.2 q).1,(p.2 q).2)
  have hF : Measurable F := Measurable.of_eval fun q =>
    (measurable_advance.comp (measurable_fst.prodMk
      ((measurable_pi_apply q).comp measurable_snd).fst)).prodMk
      ((measurable_pi_apply q).comp measurable_snd).snd
  have hj := advance_future hπ hab hf hu ht
  have hmap : MeasurePreserving (Prod.map id f) (initial π)
      ((π : Measure Profile).prod (process.map f)) :=
    (MeasurePreserving.id _).prod ⟨hf,rfl⟩
  trans ((π : Measure Profile).prod (process.map f)).map F
  · rw [sampleLaw,← hj.map_eq,Measure.map_map hF hj.measurable]
    apply Measure.map_congr
    have ha : ∀ᵐ ρ ∂process, ∀ q : J, ∀ y, advance y (ρ (a,q.val.1)) =
        advance (advance y (ρ (a,b))) (ρ (b,q.val.1)) :=
      ae_all_iff.mpr fun q => advance_at hab.le (hb _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ q.property)))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with p hp
    exact funext fun q => Prod.ext (hp q p.1) rfl
  · rw [sampleLaw,← hmap.map_eq,Measure.map_map hF hmap.measurable]
    rfl

end
end KPZ.Intervals
