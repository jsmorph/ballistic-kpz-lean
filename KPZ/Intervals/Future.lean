module

public import KPZ.Intervals.State

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile}

def clip (a : ℝ) (q : Interval) : Interval := (max a q.1,max a q.2)

@[simp] theorem clip_self (a : ℝ) : clip a (a,a) = (a,a) := by simp [clip]
theorem clip_eq {a : ℝ} {q : Interval} (hs : a ≤ q.1) (ht : a ≤ q.2) : clip a q = q := by
  simp [clip,hs,ht]

def after (a : ℝ) (z : Trajectory) : Trajectory := z ∘ clip a
def future (a : ℝ) (ρ : Timeline) : Timeline := ρ ∘ clip a

@[fun_prop] theorem measurable_after (a : ℝ) : Measurable (after a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

@[fun_prop] theorem measurable_future (a : ℝ) : Measurable (future a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- At any real cut, the entire future has the law obtained by starting
from the stationary distribution at that cut. -/
theorem after_law (hπ : StationarySlopes π) (a : ℝ) :
    MeasurePreserving (after a) (joint hπ) ((initial π).map (after a ∘ sample a)) := by
  refine ⟨measurable_after a,?_⟩
  let P := fun J : Finset Interval => ((initial π).map (after a ∘ sample a)).map J.restrict
  have (J : Finset Interval) : IsFiniteMeasure (P J) := by unfold P; infer_instance
  refine IsProjectiveLimit.unique ?_ (show IsProjectiveLimit _ P from fun _ => rfl)
  intro J
  have ha : ∀ t ∈ endpoints (J.image (clip a)), a ≤ t := by
    apply endpoints_lower
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨le_max_left _ _,le_max_left _ _⟩
  have hm := J.measurable_restrict.comp (measurable_after a)
  dsimp only [P]
  rw [Measure.map_map J.measurable_restrict (measurable_after _),
    Measure.map_map J.measurable_restrict ((measurable_after _).comp (measurable_sample _))]
  exact joint_map hπ ha hm fun _ _ he => funext fun q =>
    he _ (Finset.mem_image_of_mem (clip a) q.property)

theorem state_future (hπ : StationarySlopes π) (a : ℝ) :
    MeasurePreserving (fun z => (state a z,future a (noise z))) (joint hπ)
      ((π : Measure Profile).prod (process.map (future a))) := by
  let F : Trajectory → Profile × Timeline := fun z => (state a z,noise z)
  have hm : Measurable F := (measurable_state a).prodMk measurable_noise
  have he : (fun z => (state a z,future a (noise z))) = F ∘ after a := by
    funext z
    exact Prod.ext (by simp [state,F,after]) rfl
  rw [he]
  refine ⟨hm.comp (measurable_after _),?_⟩
  have hp : MeasurePreserving (Prod.map id (future a)) (initial π)
      ((π : Measure Profile).prod (process.map (future a))) :=
    (MeasurePreserving.id _).prod ⟨measurable_future a,rfl⟩
  rw [← Measure.map_map hm (measurable_after _),(after_law hπ a).map_eq,
    Measure.map_map hm ((measurable_after _).comp (measurable_sample _)),← hp.map_eq]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (inactive (s := a) le_rfl)] with p h
  exact Prod.ext (by simp [F,state,sample,after,h]) rfl

theorem future_observation (hπ : StationarySlopes π) (a : ℝ)
    {X : Type*} [MeasurableSpace X] {f : Timeline → X} (hf : Measurable f)
    (hu : ∀ ρ, f (future a ρ) = f ρ) :
    MeasurePreserving (fun z => (state a z,f (noise z))) (joint hπ)
      ((π : Measure Profile).prod (process.map f)) := by
  have hm : MeasurePreserving f (process.map (future a)) (process.map f) := by
    refine ⟨hf,?_⟩
    rw [Measure.map_map hf (measurable_future _)]
    simp only [Function.comp_def,hu]
  have hj := ((MeasurePreserving.id (π : Measure Profile)).prod hm).comp (state_future hπ a)
  simpa only [Function.comp_def,Prod.map,id_eq,hu] using hj

end
end KPZ.Intervals
