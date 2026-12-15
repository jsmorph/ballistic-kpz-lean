module

public import KPZ.Response.PairLaw

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {S T : Set Tile} {P A J : Set Points} {p q : Points}

/-- The exterior requirement that almost every fresh filling passes P. -/
def passes (S : Set Tile) (P : Set Points) :=
  {p | ∀ᵐ u ∂freshLaw, replace S p u ∈ P}

def success (S : Set Tile) (A J : Set Points) := A ∩ passes S (Aᶜ ∪ J)

theorem passes_measurable (S : Set Tile) (hP : MeasurableSet P) :
    MeasurableSet (passes S P) := by
  have h := measurable_measure_prodMk_left (ν := freshLaw)
    (hP.compl.preimage (measurable_replace S))
  exact measurableSet_eq_fun h measurable_const

theorem success_measurable (S : Set Tile) (ha : MeasurableSet A) (hj : MeasurableSet J) :
    MeasurableSet (success S A J) :=
  ha.inter (passes_measurable S (ha.compl.union hj))

theorem passes_replace (S : Set Tile) (P : Set Points) (p : Points) (u : Pair) :
    replace S p u ∈ passes S P ↔ p ∈ passes S P := by
  simp only [passes,Set.mem_ofPred_eq,replace_fixed]

theorem passes_ae (N : ℝ≥0) (S : Set Tile) (hP : MeasurableSet P) :
    ∀ᵐ p ∂pairLaw N, p ∈ passes S P → p ∈ P := by
  have hm : MeasurableSet {p | p ∈ passes S P → p ∈ P} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact (passes_measurable S hP).compl.union hP
  rw [← (replace_law N S).map_eq,ae_map_iff (measurable_replace S).aemeasurable hm]
  refine (Measure.ae_prod_iff_ae_ae (hm.preimage (measurable_replace S))).mpr ?_
  filter_upwards with p
  by_cases hp : p ∈ passes S P
  · exact (show ∀ᵐ u ∂freshLaw, replace S p u ∈ P from hp).mono fun _ h _ => h
  exact ae_of_all _ fun u h => (hp ((passes_replace S P p u).mp h)).elim

theorem success_ae (N : ℝ≥0) (S : Set Tile) (ha : MeasurableSet A) (hj : MeasurableSet J) :
    ∀ᵐ p ∂pairLaw N, p ∈ success S A J → p ∈ J :=
  (passes_ae N S (ha.compl.union hj)).mono fun _ h hp =>
    (h hp.2).resolve_left (not_not.mpr hp.1)

theorem passes_inside (h : T ⊆ S) (P : Set Points) (p : Points) :
    exchange T p ∈ passes S P ↔ p ∈ passes S P := by
  simp only [passes,Set.mem_ofPred_eq,replace_inside h]

theorem SameOutside.passes_iff (h : SameOutside S p q) (P : Set Points) :
    p ∈ passes S P ↔ q ∈ passes S P := by
  simp only [passes,Set.mem_ofPred_eq,h.replace_eq]

def Invariant (S : Set Tile) (A : Set Points) : Prop :=
  ∀ p, exchange S p ∈ A ↔ p ∈ A

theorem Invariant.passes_event (h : Invariant T P) (S : Set Tile) : Invariant T (passes S P) := by
  have hh (p : Points) (hp : p ∈ passes S P) : exchange T p ∈ passes S P := by
    have hu : ∀ᵐ u ∂freshLaw, replace S p u ∈ P := hp
    filter_upwards [(swap_law T).quasiMeasurePreserving.ae hu] with u h₁
    have he := replace_exchange S T p (swap T u)
    rw [swap_involutive T u] at he
    rw [he]
    exact (h _).mpr h₁
  exact fun p => ⟨fun he => exchange_twice T p ▸ hh _ he,hh p⟩

theorem Invariant.success_event (ha : Invariant T A) (hj : Invariant T J) (S : Set Tile) :
    Invariant T (success S A J) := by
  have hp : Invariant T (Aᶜ ∪ J) := fun p => or_congr (not_congr (ha p)) (hj p)
  exact fun p => and_congr (ha p) (hp.passes_event S p)

theorem Invariant.inner (ha : Invariant T A) (h : T ⊆ S) (J : Set Points) :
    Invariant T (success S A J) :=
  fun p => and_congr (ha p) (passes_inside h _ p)

end Coordinates

end Response

end
end KPZ
