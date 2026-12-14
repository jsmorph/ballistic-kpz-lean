module

public import KPZ.Intervals.Stationary

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {a b c : ℝ}

def noise (z : Trajectory) : Timeline := fun q => (z q).2
def state (a : ℝ) (z : Trajectory) : Profile := (z (a,a)).1

@[fun_prop] theorem measurable_noise : Measurable noise :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).snd

@[fun_prop] theorem measurable_state (a : ℝ) : Measurable (state a) :=
  (measurable_pi_apply _).fst

theorem noise_law (hπ : StationarySlopes π) :
    MeasurePreserving noise (joint hπ) process := by
  refine ⟨measurable_noise,IsProjectiveLimit.unique ?_ process_projective⟩
  intro J
  have hm := (J.measurable_restrict (X := fun _ => Slice)).comp measurable_noise
  have hu : ∀ z w : Trajectory, (∀ q ∈ J, z q = w q) →
      (J.restrict ∘ noise) z = (J.restrict ∘ noise) w :=
    fun _ _ h => funext fun q => congrArg Prod.snd (h q q.property)
  rw [Measure.map_map J.measurable_restrict measurable_noise,
    joint_map hπ (first_le (endpoints J)) hm hu,← process_projective J]
  change (initial π).map (J.restrict ∘ Prod.snd) = _
  rw [initial,← Measure.map_map J.measurable_restrict measurable_snd,
    measurePreserving_snd.map_eq]

theorem noise_clocks (hπ : StationarySlopes π) (a b : ℝ) :
    MeasurePreserving (fun z => noise z (a,b)) (joint hπ) (clocks (duration a b)) :=
  (clock_law a b).comp (noise_law hπ)

theorem noise_regular (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, Regular (noise z (a,b)) :=
  (noise_law hπ).quasiMeasurePreserving.ae (clock_regular a b)

theorem endpoints_lower {J : Finset Interval}
    (h : ∀ q ∈ J, a ≤ q.1 ∧ a ≤ q.2) : ∀ t ∈ endpoints J, a ≤ t := by
  intro t ht
  rcases Finset.mem_union.mp ht with h1|h2
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h1
    exact (h q hq).1
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h2
    exact (h q hq).2

theorem state_advance (hπ : StationarySlopes π) (hab : a ≤ b) :
    ∀ᵐ z ∂joint hπ, state b z = advance (state a z) (noise z (a,b)) := by
  let J : Finset Interval := {(a,a),(a,b),(b,b)}
  have ha : ∀ t ∈ endpoints J, a ≤ t := endpoints_lower (by simp [J,hab])
  have hm : Measurable (fun z => advance (state a z) (noise z (a,b))) :=
    measurable_advance.comp ((measurable_state a).prodMk
      ((measurable_pi_apply (a,b)).comp measurable_noise))
  refine joint_ae hπ ha (measurableSet_eq_fun (measurable_state b) hm) ?_ ?_
  · intro z w he
    dsimp only [state,noise]
    rw [he (b,b) (by simp [J]),he (a,a) (by simp [J]),he (a,b) (by simp [J])]
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (inactive (s := a) le_rfl)] with p hp
    simp [state,noise,sample,hp]

theorem state_future_map (hπ : StationarySlopes π) {J : Finset Interval}
    (ha : ∀ t ∈ endpoints J, a ≤ t)
    {X : Type*} [MeasurableSpace X] {f : Timeline → X} (hf : Measurable f)
    (hu : ∀ ρ η, (∀ q ∈ J, ρ q = η q) → f ρ = f η) :
    (joint hπ).map (fun z => (state a z,f (noise z))) =
      (initial π).map (fun p => (p.1,f p.2)) := by
  have hb : ∀ t ∈ endpoints (insert (a,a) J), a ≤ t := by
    apply endpoints_lower
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ⟨le_rfl,le_rfl⟩
    · exact ⟨ha _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)),
        ha _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))⟩
  have hm : Measurable (fun z => (state a z,f (noise z))) :=
    (measurable_state a).prodMk (hf.comp measurable_noise)
  rw [joint_map hπ hb hm]
  · apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (inactive (s := a) le_rfl)] with p hp
    exact Prod.ext (by simp [state,sample,hp]) rfl
  · intro z w h
    have h1 : state a z = state a w := congrArg Prod.fst (h _ (Finset.mem_insert_self _ _))
    have h2 : f (noise z) = f (noise w) :=
      hu _ _ fun q hq => congrArg Prod.snd (h _ (Finset.mem_insert_of_mem hq))
    exact Prod.ext h1 h2

theorem state_clocks (hπ : StationarySlopes π) (hab : a ≤ b) :
    MeasurePreserving (fun z => (state a z,noise z (a,b))) (joint hπ)
      ((π : Measure Profile).prod (clocks (duration a b))) := by
  have h := state_future_map hπ (J := {(a,b)}) (a := a) (endpoints_lower (by simp [hab]))
    (measurable_pi_apply (a,b)) (fun _ _ hu => hu _ (by simp))
  exact ⟨(measurable_state _).prodMk ((measurable_pi_apply _).comp measurable_noise),
    h.trans ((MeasurePreserving.id (π : Measure Profile)).prod (clock_law a b)).map_eq⟩

theorem state_law (hπ : StationarySlopes π) (a : ℝ) :
    MeasurePreserving (state a) (joint hπ) (π : Measure Profile) :=
  measurePreserving_fst.comp (state_clocks hπ (le_refl a))

theorem rise_add (hπ : StationarySlopes π) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ z ∂joint hπ, ∀ x, rise x (state a z) (noise z (a,c)) =
      rise x (state a z) (noise z (a,b)) + rise x (state b z) (noise z (b,c)) := by
  filter_upwards [state_advance hπ hab,
    (noise_law hπ).quasiMeasurePreserving.ae (rise_at hab hbc)] with z hz he
  intro x
  rw [hz]
  exact he _ _

end
end KPZ.Intervals
