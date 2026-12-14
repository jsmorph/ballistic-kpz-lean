module

public import KPZ.Intervals.Composition
public import KPZ.Intervals.Independent

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {S : Finset ℝ} {s t : ℝ}

/-- The adjacent subintervals, indexed by their endpoint pairs. -/
def cells (S : Finset ℝ) : Finset Interval :=
  (S ×ˢ S).filter fun q => q.1 < q.2 ∧ ∀ u ∈ S, ¬ (q.1 < u ∧ u < q.2)

theorem mem_cells {q : Interval} :
    q ∈ cells S ↔ (q.1 ∈ S ∧ q.2 ∈ S) ∧ q.1 < q.2 ∧ ∀ u ∈ S, ¬ (q.1 < u ∧ u < q.2) := by
  rw [cells,Finset.mem_filter,Finset.mem_product]

theorem cells_pos (S : Finset ℝ) (q : cells S) : q.val.1 < q.val.2 :=
  (mem_cells.mp q.property).2.1

theorem cells_separated (S : Finset ℝ) : Separated (fun q : cells S => q.val) := by
  intro a b h
  obtain ⟨⟨ha,ha'⟩,hpa,hea⟩ := mem_cells.mp a.property
  obtain ⟨⟨hb,hb'⟩,hpb,heb⟩ := mem_cells.mp b.property
  by_contra! h'
  have he : a.val.1 = b.val.1 := le_antisymm
    (le_of_not_gt (fun h'lt => heb _ ha ⟨h'lt,h'.2⟩))
    (le_of_not_gt (fun h'lt => hea _ hb ⟨h'lt,h'.1⟩))
  apply h
  apply Subtype.ext
  refine Prod.ext he (le_antisymm ?_ ?_)
  · exact le_of_not_gt fun hh => hea _ hb' ⟨he.symm ▸ hpb,hh⟩
  · exact le_of_not_gt fun hh => heb _ ha' ⟨he ▸ hpa,hh⟩

def Coherent (S : Finset ℝ) (ρ : Timeline) : Prop :=
  (∀ a b : S, b.val ≤ a.val → ρ (a,b) = empty) ∧
  (∀ a b c : S, a.val ≤ b.val → b.val ≤ c.val → ρ (a,c) = join (ρ (a,b),ρ (b,c)))

theorem coherent_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Timeline}
    (hz : ∀ {s t : ℝ}, t ≤ s → ∀ᵐ ω ∂μ, X ω (s,t) = empty)
    (hc : ∀ {s t u : ℝ}, s ≤ t → t ≤ u →
      ∀ᵐ ω ∂μ, X ω (s,u) = join (X ω (s,t),X ω (t,u))) (S : Finset ℝ) :
    ∀ᵐ ω ∂μ, Coherent S (X ω) := by
  apply Eventually.and
  · exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun h => hz h
  · exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      ae_all_iff.mpr fun h => ae_all_iff.mpr fun h' => hc h h'

theorem reconstruct (hs : s ∈ S) (ht : t ∈ S) :
    ∃ f : (cells S → Slice) → Slice, Measurable f ∧
      ∀ ρ, Coherent S ρ → f ((cells S).restrict ρ) = ρ (s,t) := by
  let interior (a b : ℝ) := S.filter fun x => a < x ∧ x < b
  generalize hn : (interior s t).card = n
  induction n using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    rcases le_or_gt t s with h|h
    · exact ⟨fun _ => empty,measurable_const,fun ρ he =>
        (he.1 ⟨s,hs⟩ ⟨t,ht⟩ h).symm⟩
    by_cases hc : ∀ u ∈ S, ¬ (s < u ∧ u < t)
    · let c : cells S := ⟨(s,t),mem_cells.mpr ⟨⟨hs,ht⟩,h,hc⟩⟩
      exact ⟨fun ω => ω c,measurable_pi_apply c,fun _ _ => rfl⟩
    push Not at hc
    obtain ⟨u,hu,hsu,hut⟩ := hc
    have hmem : u ∈ interior s t := Finset.mem_filter.mpr ⟨hu,hsu,hut⟩
    have hl : interior s u ⊆ interior s t := by
      intro x hx
      obtain ⟨hx,h1,h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,h1,h2.trans hut⟩
    have hr : interior u t ⊆ interior s t := by
      intro x hx
      obtain ⟨hx,h1,h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,hsu.trans h1,h2⟩
    have h1 : (interior s u).card < n := hn ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hl).mpr ⟨u,hmem,by simp [interior]⟩)
    have h2 : (interior u t).card < n := hn ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hr).mpr ⟨u,hmem,by simp [interior]⟩)
    obtain ⟨f,hf,ef⟩ := ih _ h1 hs hu rfl
    obtain ⟨g,hg,eg⟩ := ih _ h2 hu ht rfl
    refine ⟨fun ω => join (f ω,g ω),measurable_join.comp (hf.prodMk hg),?_⟩
    intro ρ he
    dsimp only
    rw [ef ρ he,eg ρ he]
    exact (he.2 ⟨s,hs⟩ ⟨u,hu⟩ ⟨t,ht⟩ hsu.le hut.le).symm


def cellLaw (S : Finset ℝ) : Measure (cells S → Slice) :=
  Measure.pi fun q : cells S => clocks (duration q.val.1 q.val.2)

theorem cells_law (S : Finset ℝ) :
    MeasurePreserving (cells S).restrict process (cellLaw S) :=
  independent_law (q := fun q : cells S => q.val) (cells_pos S) (cells_separated S)

/-- Independent consecutive increments and consistency at each deterministic cut
determine the joint law for the entire family of real intervals. -/
theorem process_of_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Timeline}
    (hX : Measurable X)
    (hz : ∀ {s t : ℝ}, t ≤ s → ∀ᵐ ω ∂μ, X ω (s,t) = empty)
    (hc : ∀ {s t u : ℝ}, s ≤ t → t ≤ u →
      ∀ᵐ ω ∂μ, X ω (s,u) = join (X ω (s,t),X ω (t,u)))
    (hi : ∀ S : Finset ℝ, MeasurePreserving (fun ω => (cells S).restrict (X ω)) μ (cellLaw S)) :
    MeasurePreserving X μ process := by
  refine ⟨hX,IsProjectiveLimit.unique ?_ process_projective⟩
  intro J
  let S := endpoints J
  have hf (q : J) : ∃ f : (cells S → Slice) → Slice, Measurable f ∧
      ∀ ρ, Coherent S ρ → f ((cells S).restrict ρ) = ρ q.val :=
    reconstruct (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst q.property))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd q.property))
  choose f hm he using hf
  let F : (cells S → Slice) → J → Slice := fun w q => f q w
  have hF : Measurable F := Measurable.of_eval hm
  rw [← process_projective J, Measure.map_map J.measurable_restrict hX]
  trans (cellLaw S).map F
  · rw [← (hi S).map_eq,Measure.map_map hF (hi S).measurable]
    apply Measure.map_congr
    filter_upwards [coherent_ae hz hc S] with ω hω
    exact funext fun q => (he q _ hω).symm
  · rw [← (cells_law S).map_eq,Measure.map_map hF (cells_law S).measurable]
    apply Measure.map_congr
    filter_upwards [coherent_ae (X := id) inactive concat S] with ρ hρ
    exact funext fun q => he q _ hρ

end
end KPZ.Intervals
