module

public import KPZ.Response.ShellTrials
public import KPZ.Response.LocalCover

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

namespace Shell

variable {N : ℝ≥0} {S T : Set Tile} {E : Set Points} {p q : Points} {ε : ℝ}

theorem stable_swap (h : SameOutside S p q) (T : Set Tile) :
    SameOutside S (exchange T p) (exchange T q) := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro i hi
    change fill T p.1.2 p.2.2 i = fill T q.1.2 q.2.2 i
    simp only [fill,h.2.2.1 hi,h.2.2.2 hi]
  · intro i hi
    change fill T p.2.2 p.1.2 i = fill T q.2.2 q.1.2 i
    simp only [fill,h.2.2.1 hi,h.2.2.2 hi]

theorem swapped_rare (he : MeasurableSet E) (h : Rare N E ε) (S : Set Tile) :
    Rare N (exchange S ⁻¹' E) ε := by
  filter_upwards [h] with c hc
  have hm : MeasurableSet (sectionAt E c) :=
    he.preimage ((packPair_law 1).measurable.comp (measurable_const.prodMk measurable_id))
  exact ((swap_law S).measureReal_preimage hm.nullMeasurableSet).trans_le hc

/-- Closing a local test under m swaps multiplies its failure bound by at most 2^m. -/
theorem close_under {ι : Type} (W : ι → Set Tile) (I : Finset ι)
    (he : MeasurableSet E) (hs : Outside S E) (hr : Rare N Eᶜ ε) :
    ∃ F ⊆ E, MeasurableSet F ∧ Outside S F ∧ Rare N Fᶜ (2^I.card*ε) ∧
      ∀ i ∈ I, Invariant (W i) F := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨E,Set.Subset.rfl,he,hs,by simpa,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨F,hF,hm,ho,hb,hv⟩ := ih
    let G := exchange (W i) ⁻¹' F
    have hu : Outside S G := fun _ _ h => ho (stable_swap h _)
    refine ⟨F ∩ G,Set.inter_subset_left.trans hF,hm.inter (hm.preimage (measurable_exchange _)),
      ho.inter hu,?_,?_⟩
    · rw [Set.compl_inter,Finset.card_insert_of_notMem hi,pow_succ,mul_right_comm,mul_two]
      exact hb.union (swapped_rare hm.compl hb _)
    intro j hj p
    obtain rfl|hj := Finset.mem_insert.mp hj
    · simp only [G,Set.mem_inter_iff,Set.mem_preimage,exchange_twice,and_comm]
    have hcomm : exchange (W i) (exchange (W j) p) = exchange (W j) (exchange (W i) p) :=
      congrArg (fun u => packPair ((group p).1,u)) (swap_commute (W i) (W j) (group p).2)
    simp only [G,Set.mem_inter_iff,Set.mem_preimage,hcomm,hv j hj _]

theorem both_inputs {U : Set Input} (h : Depends S U) (hμ : law.real Uᶜ ≤ ε) (N : ℝ≥0) :
    ∃ E : Set Points, MeasurableSet E ∧ Outside Sᶜ E ∧ Rare N Eᶜ (2*ε) ∧
      ∀ p ∈ E, p.1.2 ∈ U ∧ p.2.2 ∈ U := by
  obtain ⟨V,hV,hm,hl,hv⟩ := (show Depends S Uᶜ from
    fun _ _ hh => not_congr (h hh)).cover
  let E := {p : Points | p.1.2 ∉ V ∧ p.2.2 ∉ V}
  refine ⟨E,(hm.compl.preimage measurable_fst.snd).inter (hm.compl.preimage measurable_snd.snd),
    ?_,?_,fun p hp => ⟨of_not_not (fun h => hp.1 (hV h)),of_not_not (fun h => hp.2 (hV h))⟩⟩
  · intro p q h
    rw [SameOutside,compl_compl] at h
    exact and_congr (not_congr (hl h.2.2.1)) (not_congr (hl h.2.2.2))
  refine ae_of_all _ fun c => ?_
  have he : sectionAt Eᶜ c ⊆ (Prod.fst ⁻¹' V) ∪ (Prod.snd ⁻¹' V) :=
    fun p hp => or_iff_not_imp_left.mpr fun h => of_not_not fun h' => hp ⟨h,h'⟩
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  rw [measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet,
    measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet,two_mul,
    Measure.real_def,hv]
  exact add_le_add hμ hμ

namespace Grid

variable {D M : ℕ} (g : Grid D M) (j : Fin D) (i : Fin M)

/-- Swaps smaller than the shell leave its test unchanged. -/
def active := Finset.univ.filter fun l : Fin M => i ≤ l ∧ j.val ≤ g.level l

theorem active_card : (g.active j i).card ≤ (g.distance j i).natAbs + 1 := by
  rw [← Finset.card_range ((g.distance j i).natAbs + 1)]
  apply Finset.card_le_card_of_injOn (fun l : Fin M => l.val-i.val)
  · intro l hl
    obtain ⟨_,hil,hj⟩ := Finset.mem_filter.mp hl
    have hh := g.step i l
    rw [Finset.mem_coe,Finset.mem_range]
    simp only [distance]
    omega
  intro l hl m hm he
  have hl' := (Finset.mem_filter.mp hl).2.1
  have hm' := (Finset.mem_filter.mp hm).2.1
  dsimp only at he
  omega

theorem close_input {U : Set Input} (h : Depends (region j.val) U)
    (hμ : law.real Uᶜ ≤ ε) (N : ℝ≥0) :
    ∃ E : Set Points, MeasurableSet E ∧ Outside (region j.val)ᶜ E ∧
      Rare N Eᶜ (2^(g.active j i).card*(2*ε)) ∧
      (∀ l, i ≤ l → Invariant (g.window l).box E) ∧ ∀ p ∈ E, p.1.2 ∈ U ∧ p.2.2 ∈ U := by
  obtain ⟨A,ha,hs,hr,hu⟩ := both_inputs h hμ N
  obtain ⟨E,he,hm,ho,hb,hv⟩ := close_under (fun l => (g.window l).box) (g.active j i) ha hs hr
  refine ⟨E,hm,ho,hb,?_,fun _ hp => hu _ (he hp)⟩
  intro l hl
  by_cases hj : j.val ≤ g.level l
  · exact hv l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hj⟩)
  have ht : (g.window l).box ⊆ (region j.val)ᶜ := by
    intro t hh
    have ht : t ∈ band (2^g.level l) := by
      rw [← g.radius]
      exact ⟨hh.1,hh.2.1⟩
    exact fun hi => Set.disjoint_left.mp (region_disjoint (not_le.mp hj)) ht hi
  intro p
  exact (ho ((sameOutside_exchange _ p).mono ht)).symm

end Grid

end Shell

end Coordinates

end Response

end
end KPZ
