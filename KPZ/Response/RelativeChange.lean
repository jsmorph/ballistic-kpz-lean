module

public import KPZ.Response.IntervalTests

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

def Same (S : Set Tile) (u v : Pair) := Set.EqOn u.1 v.1 S ∧ Set.EqOn u.2 v.2 S

/-- A change in relative coordinates.  Only the clocks on R are read,
and only the clocks on S may be changed. -/
structure Modification (R S : Set Tile) (C : ℝ) where
  space : Type
  [meas : MeasurableSpace space]
  ν : Measure space
  [prob : IsProbabilityMeasure ν]
  act : Pair × space → Pair
  measurable : Measurable act
  density : (freshLaw.prod ν).map act ≤ ENNReal.ofReal C • freshLaw
  support : ∀ u z, Same Sᶜ u (act (u,z))
  reads : ∀ ⦃u v⦄, Same R u v → ∀ z, Same R (act (u,z)) (act (v,z))

attribute [instance] Modification.meas Modification.prob

namespace Modification

variable {R S : Set Tile} {C : ℝ} {w : Window} (a : Modification R S C)

def apply (p : Points × a.space) : Points :=
  packPair ((group p.1).1,a.act ((group p.1).2,p.2))

def regroup (p : Points × a.space) : (Center × Center) × Pair × a.space :=
  ((group p.1).1,(group p.1).2,p.2)

theorem regroup_law (N : ℝ≥0) : MeasurePreserving a.regroup ((pairLaw N).prod a.ν)
    ((centerPairs N).prod (freshLaw.prod a.ν)) :=
  (measurePreserving_prodAssoc _ _ _).comp ((group_law N).prod (MeasurePreserving.id a.ν))

theorem apply_measurable : Measurable a.apply :=
  (packPair_law 1).measurable.comp
    ((measurable_id.prodMap a.measurable).comp (a.regroup_law 1).measurable)

theorem apply_density (N : ℝ≥0) :
    ((pairLaw N).prod a.ν).map a.apply ≤ ENNReal.ofReal C • pairLaw N := by
  have hm : Measurable (Prod.map (id : Center × Center → _) a.act) :=
    measurable_id.prodMap a.measurable
  have h := Measure.prod_mono (le_refl (centerPairs N)) a.density
  rw [Measure.prod_smul_right] at h
  have hp := packPair_law N
  have hr := a.regroup_law N
  have he : ((pairLaw N).prod a.ν).map a.apply =
      ((centerPairs N).prod ((freshLaw.prod a.ν).map a.act)).map packPair := by
    have hg := Measure.map_prod_map (centerPairs N) (freshLaw.prod a.ν)
      measurable_id a.measurable
    rw [Measure.map_id] at hg
    rw [hg,← hr.map_eq,Measure.map_map hm hr.measurable,
      Measure.map_map hp.measurable (hm.comp hr.measurable)]
    rfl
  rw [he]
  exact (Measure.map_mono h hp.measurable).trans_eq
    ((Measure.map_smul _ hp.measurable.aemeasurable).trans (congrArg _ hp.map_eq))

theorem apply_support (p : Points) (z : a.space) : SameOutside S p (a.apply (p,z)) :=
  ⟨rfl,rfl,a.support (group p).2 z⟩

theorem apply_reads {p q : Points} (h : SameOutside Rᶜ p q) (z : a.space) :
    SameOutside Rᶜ (a.apply (p,z)) (a.apply (q,z)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [compl_compl] at h₃ h₄
  refine ⟨h₁,h₂,?_⟩
  rw [compl_compl]
  exact a.reads (u := (group p).2) (v := (group q).2) ⟨h₃,h₄⟩ z

theorem apply_local (hs : S ⊆ R) (hr : Disjoint w.hole R)
    {p q : Points} (h : SameOutside w.hole p q) (z : a.space) :
    SameOutside w.hole (a.apply (p,z)) (a.apply (q,z)) := by
  have ht := a.apply_reads (h.mono (Set.disjoint_left.mp hr)) z
  obtain ⟨_,_,ht₁,ht₂⟩ := ht
  rw [compl_compl] at ht₁ ht₂
  have hu := ((a.apply_support p z).mono hs).symm
  have hv := (a.apply_support q z).mono hs
  refine ⟨h.1,h.2.1,fun i hi => ?_,fun i hi => ?_⟩
  · by_cases hR : i ∈ R
    · exact ht₁ hR
    · exact (hu.2.2.1 hR).trans ((h.2.2.1 hi).trans (hv.2.2.1 hR))
  · by_cases hR : i ∈ R
    · exact ht₂ hR
    · exact (hu.2.2.2 hR).trans ((h.2.2.2 hi).trans (hv.2.2.2 hR))

def lift (N : ℝ≥0) (hs : S ⊆ R) (hr : Disjoint w.hole R) : Change N C w where
  rows := S
  disjoint := hs.trans (Set.disjoint_left.mp hr.symm)
  space := a.space
  ν := a.ν
  act := a.apply
  measurable := a.apply_measurable
  density := a.apply_density N
  support := a.apply_support
  local_change := fun _ _ h z => a.apply_local hs hr h z

end Modification

end Coordinates

end Response

end
end KPZ
