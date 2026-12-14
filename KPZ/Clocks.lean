module

public import KPZ.Slabs
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

@[expose] public section

namespace KPZ

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section

abbrev Slice := Box → History

scoped instance : TopologicalSpace History := ⊥
scoped instance : DiscreteTopology History := ⟨rfl⟩
scoped instance : BorelSpace History := ⟨borel_eq_top_of_discrete.symm⟩

def views (J : Finset Box) (r : History) (B : J) := restrict B.val r

def jointLaw (t : ℝ≥0) (J : Finset Box) : Measure (J → History) :=
  (historyLaw (J.biUnion id) t).map (views J)

instance (t : ℝ≥0) (J : Finset Box) : IsProbabilityMeasure (jointLaw t J) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem projective (t : ℝ≥0) :
    IsProjectiveMeasureFamily (α := fun _ : Box => History) (jointLaw t) := by
  intro I J h
  unfold jointLaw
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ => History) h) .of_discrete,
    ← restrict_historyLaw (Finset.biUnion_subset_biUnion_of_subset_left id h),
    Measure.map_map .of_discrete .of_discrete]
  congr 1
  funext r B
  exact restrict_restrict (Finset.subset_biUnion_of_mem id B.property) r

def clocks (t : ℝ≥0) : Measure Slice := projectiveLimit _ (projective t)

theorem clocks_projective (t : ℝ≥0) : IsProjectiveLimit (clocks t) (jointLaw t) :=
  isProjectiveLimit_projectiveLimit (projective t)

instance (t : ℝ≥0) : IsProbabilityMeasure (clocks t) :=
  (clocks_projective t).isProbabilityMeasure

theorem clocks_view (t : ℝ≥0) (J : Finset Box) {B : Box} (h : B ∈ J) :
    MeasurePreserving (fun ω : Slice => ω B) (clocks t) (historyLaw B t) := by
  let p : (J → History) → History := fun v => v ⟨B,h⟩
  have hm : Measurable p := measurable_pi_apply _
  refine ⟨measurable_pi_apply _, ?_⟩
  change (clocks t).map (p ∘ J.restrict) = _
  rw [← Measure.map_map hm J.measurable_restrict, clocks_projective t J, jointLaw,
    Measure.map_map hm .of_discrete]
  exact restrict_historyLaw (Finset.subset_biUnion_of_mem id h) t

theorem clocks_in (t : ℝ≥0) (B : Box) :
    MeasurePreserving (fun ω : Slice => ω B) (clocks t) (historyLaw B t) :=
  clocks_view t {B} (Finset.mem_singleton_self B)

def Consistent (ω : Slice) : Prop :=
  ∀ A B : Box, A ⊆ B → restrict A (ω B) = ω A

theorem clocks_consistent (t : ℝ≥0) : ∀ᵐ ω ∂clocks t, Consistent ω := by
  unfold Consistent
  refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun B => ?_
  by_cases h : A ⊆ B
  · let J : Finset Box := {A,B}
    let a : J := ⟨A,by simp [J]⟩
    let b : J := ⟨B,by simp [J]⟩
    let P : (J → History) → Prop := fun x => restrict A (x b) = x a
    have hp : ∀ᵐ x ∂jointLaw t J, P x := by
      rw [jointLaw,ae_map_iff Measurable.of_discrete.aemeasurable .of_discrete]
      exact Filter.Eventually.of_forall fun r => restrict_restrict h r
    rw [← clocks_projective t J,ae_map_iff (J.measurable_restrict (X := fun _ => History)).aemeasurable .of_discrete] at hp
    exact hp.mono fun _ hv _ => hv
  · exact Filter.Eventually.of_forall fun _ hab => False.elim (h hab)

theorem clocks_of_views {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : ℝ≥0}
    (X : Ω → Slice) (hc : ∀ᵐ ω ∂μ, Consistent (X ω))
    (hv : ∀ B, MeasurePreserving (fun ω => X ω B) μ (historyLaw B t)) :
    MeasurePreserving X μ (clocks t) := by
  have hm : Measurable X := Measurable.of_eval fun B => (hv B).measurable
  refine ⟨hm, IsProjectiveLimit.unique ?_ (clocks_projective t)⟩
  intro J
  rw [Measure.map_map (J.measurable_restrict (X := fun _ => History)) hm, jointLaw,
    ← (hv (J.biUnion id)).map_eq, Measure.map_map .of_discrete (hv _).measurable]
  apply Measure.map_congr
  filter_upwards [hc] with ω h
  funext B
  exact (h B.val _ (Finset.subset_biUnion_of_mem id B.property)).symm

def reverse (ω : Slice) : Slice := fun B => (ω B).reverse

theorem reverse_clocks (t : ℝ≥0) :
    MeasurePreserving reverse (clocks t) (clocks t) := by
  apply clocks_of_views
  · filter_upwards [clocks_consistent t] with ω h
    intro A B hAB
    unfold reverse
    rw [← h A B hAB]
    exact List.filter_reverse
  · intro B
    exact (show MeasurePreserving List.reverse (historyLaw B t) (historyLaw B t) from
      ⟨.of_discrete, reverse_historyLaw B t⟩).comp (clocks_in t B)

def join (p : Slice × Slice) : Slice := fun B => p.1 B ++ p.2 B

theorem join_clocks (s t : ℝ≥0) :
    MeasurePreserving join ((clocks s).prod (clocks t)) (clocks (s+t)) := by
  apply clocks_of_views
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent s),
      Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t)] with ω h g
    intro A B hAB
    unfold join
    rw [restrict_append,h A B hAB,g A B hAB]
  · intro B
    exact (append_historyLaw B s t).comp ((clocks_in s B).prod (clocks_in t B))

end
end KPZ
