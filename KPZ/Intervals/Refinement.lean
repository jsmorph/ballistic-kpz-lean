module

public import KPZ.Intervals.Cuts

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {S : Finset ℝ} {μ ν : Measure Timeline} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {s u t : ℝ}

theorem measurable_prepend (s t : ℝ) (ω : Slice) : Measurable (attach s t ω) :=
  (measurable_attach _ _).comp (measurable_const.prodMk measurable_id)

theorem Same.prepend (h : Same S μ ν) (s t : ℝ) : Same S (step s t μ) (step s t ν) := by
  intro f hf hs
  rw [step_integral _ _ _ hf,step_integral _ _ _ hf]
  apply lintegral_congr
  intro ω
  refine h _ (hf.comp (measurable_prepend _ _ _)) ?_
  intro ρ η he
  apply hs
  intro a ha b hb
  simp only [attach,he a ha b hb]

theorem invisible_step (μ : Measure Timeline) [IsProbabilityMeasure μ]
    (h : ∀ a ∈ S, ∀ b ∈ S, ¬(a ≤ s ∧ t ≤ b)) : Same S (step s t μ) μ := by
  intro f hf hs
  rw [step_integral _ _ _ hf]
  have he (ω ρ) : f (attach s t ω ρ) = f ρ := hs _ _ fun a ha b hb =>
    ite_eq_right (h a ha b hb)
  simp_rw [he]
  simp

theorem split_step (μ : Measure Timeline) [IsProbabilityMeasure μ] (hs : s < u) (ht : u < t)
    (h : ∀ a ∈ S, a ≤ s ∨ t ≤ a) :
    Same S (step s u (step u t μ)) (step s t μ) := by
  intro f hf hu
  have hm : Measurable (fun ω => ∫⁻ ρ, f (attach s t ω ρ) ∂μ) :=
    Measurable.lintegral_prod_right (hf.comp (measurable_attach _ _))
  have hj := (join_clocks (duration s u) (duration u t)).lintegral_comp hm
  rw [duration_add hs.le ht.le] at hj
  rw [step_integral _ _ _ hf,step_integral _ _ _ hf,← hj]
  rw [lintegral_prod _ (by exact (hm.comp measurable_join).aemeasurable)]
  apply lintegral_congr
  intro ω
  rw [step_integral _ _ _ (F := fun ρ => f (attach s u ω ρ)) (hf.comp (measurable_prepend s u ω))]
  apply lintegral_congr
  intro η
  apply lintegral_congr
  intro ρ
  apply hu
  intro a ha b hb
  have ha' : a ≤ u ↔ a ≤ s := ⟨fun hx => (h a ha).resolve_right (by linarith),
    fun hx => hx.trans hs.le⟩
  have hb' : u ≤ b ↔ t ≤ b := ⟨fun hx => (h b hb).resolve_left (by linarith),
    fun hx => ht.le.trans hx⟩
  simp only [attach,ha',hb']
  split <;> simp [*,join_assoc]


theorem insert_after {l : List ℝ} (hl : (s::l).SortedLT) (hu : s < u) (hne : u ∉ l)
    (hc : ∀ a ∈ S, a ≤ s ∨ a ∈ l) :
    Same S (fromCut s (l.orderedInsert (· ≤ ·) u)) (fromCut s l) := by
  induction l generalizing s with
  | nil =>
    rw [List.orderedInsert_nil,fromCut]
    apply invisible_step
    intro a ha b hb h
    have he : b ≤ s := by simpa using hc b hb
    exact hu.not_ge (h.2.trans he)
  | cons t l ih =>
    obtain ⟨hs,hl⟩ := List.sortedLT_cons.mp hl
    have hst := (hs t (by simp)).le
    have ht := (List.sortedLT_cons.mp hl).1
    simp only [List.mem_cons, not_or] at hne
    rw [List.orderedInsert_cons]
    rcases lt_or_gt_of_ne hne.1 with h|h
    · rw [ite_eq_left h.le,fromCut,fromCut]
      apply split_step _ hu h
      intro a ha
      rcases hc a ha with hs | hx
      · exact Or.inl hs
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inr le_rfl
      · exact Or.inr (ht _ hx).le
    · rw [ite_eq_right h.not_ge,fromCut,fromCut]
      apply Same.prepend
      refine ih hl h hne.2 ?_
      intro a ha
      rcases hc a ha with hs | hx
      · exact Or.inl (hs.trans hst)
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inl le_rfl
      · exact Or.inr hx

theorem insert_partition {l : List ℝ} (hl : l.SortedLT) (hne : u ∉ l)
    (hc : ∀ a ∈ S, a ∈ l) :
    Same S (partition (l.orderedInsert (· ≤ ·) u)) (partition l) := by
  cases l with
  | nil => rw [List.orderedInsert_nil,partition,partition,fromCut]; exact Same.refl _ _
  | cons s l =>
    obtain ⟨hs,hl⟩ := List.sortedLT_cons.mp hl
    simp only [List.mem_cons,not_or] at hne
    rw [List.orderedInsert_cons]
    rcases lt_or_gt_of_ne hne.1 with h|h
    · rw [ite_eq_left h.le,partition,partition,fromCut]
      apply invisible_step
      intro a ha b hb he
      rcases List.mem_cons.mp (hc a ha) with rfl|hx
      · exact h.not_ge he.1
      · exact h.not_ge ((hs a hx).le.trans he.1)
    · rw [ite_eq_right h.not_ge,partition,partition]
      apply insert_after (List.sortedLT_cons.mpr ⟨hs,hl⟩) h hne.2
      intro a ha
      rcases List.mem_cons.mp (hc a ha) with rfl|hx
      · exact Or.inl le_rfl
      · exact Or.inr hx

theorem sort_insert (hu : u ∉ S) :
    (insert u S).sort (· ≤ ·) = (S.sort (· ≤ ·)).orderedInsert (· ≤ ·) u := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (Finset.pairwise_sort _ (· ≤ ·)) (List.Pairwise.orderedInsert _ _ (Finset.pairwise_sort _ _))
  apply List.Perm.trans _ (List.perm_orderedInsert _ _ _).symm
  apply (List.perm_ext_iff_of_nodup (Finset.sortedLT_sort _).nodup
    (List.nodup_cons.mpr ⟨by simpa using hu,(Finset.sortedLT_sort S).nodup⟩)).mpr
  simp

theorem insert_same (S : Finset ℝ) (u : ℝ) : Same S (finiteLaw (insert u S)) (finiteLaw S) := by
  by_cases hu : u ∈ S
  · rw [Finset.insert_eq_of_mem hu]
    exact Same.refl _ _
  rw [finiteLaw,finiteLaw,sort_insert hu]
  exact insert_partition (Finset.sortedLT_sort S) (by simpa using hu) (fun _ h => by simpa)

theorem refine_same {T : Finset ℝ} (h : S ⊆ T) : Same S (finiteLaw T) (finiteLaw S) := by
  suffices he : ∀ U : Finset ℝ, Same S (finiteLaw (S ∪ U)) (finiteLaw S) by
    simpa only [Finset.union_eq_right.mpr h] using he T
  intro U
  induction U using Finset.induction_on with
  | empty => rw [Finset.union_empty]; exact Same.refl _ _
  | @insert a U _ ih =>
    rw [Finset.union_insert]
    exact ((insert_same _ a).mono Finset.subset_union_left).trans ih

end
end KPZ.Intervals
