module

public import KPZ.Intervals.Process
public import KPZ.Grid

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {s t u : ℝ} {S T : Finset ℝ} {μ ν : Measure Timeline}

theorem Uses.mono {X : Type*} {f : Timeline → X} (h : Uses S f) (hST : S ⊆ T) :
    Uses T f := fun ρ η he => h ρ η fun a ha b hb => he a (hST ha) b (hST hb)

theorem Same.ae (h : Same S μ ν) {p : Timeline → Prop}
    (hp : MeasurableSet {ρ | p ρ}) (hu : Uses S p) (he : ∀ᵐ ρ ∂ν, p ρ) :
    ∀ᵐ ρ ∂μ, p ρ := by
  rw [ae_iff] at he ⊢
  have hm : MeasurableSet {ρ | ¬ p ρ} := hp.compl
  have hu' : Uses S ({ρ | ¬ p ρ}.indicator (1 : Timeline → ℝ≥0∞)) := by
    intro ρ η hh
    by_cases hρ : p ρ
    · have hη : p η := (hu ρ η hh).mp hρ
      simp [hρ,hη]
    · have hη : ¬p η := mt (hu ρ η hh).mpr hρ
      simp [hρ,hη]
  have hs := h _ (measurable_one.indicator hm) hu'
  simpa only [lintegral_indicator_one hm,he] using hs

theorem empty_of_before {a : ℝ} {l : List ℝ} (hl : (a::l).SortedLT)
    (h : t ≤ a ∨ t ≤ s) : ∀ᵐ ρ ∂fromCut a l, ρ (s,t) = empty := by
  induction l generalizing a with
  | nil => rw [fromCut]; exact (ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr rfl
  | cons b l ih =>
    have ⟨ha,hb⟩ := List.sortedLT_cons.mp hl
    have hab := ha b (by simp)
    have he : ¬(s ≤ a ∧ b ≤ t) := by rcases h with h|h <;> rintro ⟨_,_⟩ <;> linarith
    rw [fromCut,step,ae_map_iff (measurable_attach _ _).aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply (s,t)) measurable_const)]
    have hi := ih hb (h.imp_left (fun q => q.trans hab.le))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hi] with p hp
    simpa only [attach,ite_eq_right he] using hp

theorem inactive (h : t ≤ s) : ∀ᵐ ρ ∂process, ρ (s,t) = empty := by
  let S : Finset ℝ := {s,t}
  apply (process_same S).ae (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  · intro ρ η he
    dsimp only
    rw [he s (by simp [S]) t (by simp [S])]
  have hl := Finset.sortedLT_sort S
  rw [finiteLaw]
  cases hL : S.sort (· ≤ ·) with
  | nil => rw [partition]; exact (ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)).mpr rfl
  | cons a l =>
    rw [hL] at hl
    exact empty_of_before hl (Or.inr h)

theorem clocks_zero : clocks 0 = Measure.dirac empty := by
  have h : ∀ᵐ ω ∂clocks 0, ω = empty := by
    have hh : ∀ᵐ ω ∂clocks 0, ∀ B, ω B = [] := by
      apply ae_all_iff.mpr
      intro B
      apply (clocks_in 0 B).quasiMeasurePreserving.ae (p := fun r => r = [])
      rw [historyLaw_zero]
      simp
    exact hh.mono fun ω h => funext h
  have he : (clocks 0).map id = (clocks 0).map (fun _ => empty) :=
    Measure.map_congr (show id =ᵐ[clocks 0] fun _ => empty from h)
  rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at he


theorem future_joint {X : Type*} [MeasurableSpace X] {f : Timeline → X}
    (h : s < t) (hf : Measurable f) (hu : Uses S f) (ht : ∀ a ∈ S, t ≤ a) :
    MeasurePreserving (fun ρ => (ρ (s,t),f ρ)) process
      ((clocks (duration s t)).prod (process.map f)) := by
  let l := (S.erase t).sort (· ≤ ·)
  have hl (a : ℝ) (ha : a ∈ l) : t < a := by
    obtain ⟨hne,ha'⟩ := Finset.mem_erase.mp (Finset.mem_sort _ |>.mp ha)
    exact lt_of_le_of_ne (ht a ha') (Ne.symm hne)
  have ht' : (t::l).SortedLT := List.sortedLT_cons.mpr ⟨hl, Finset.sortedLT_sort _⟩
  have hs' : (s::t::l).SortedLT := by
    refine List.sortedLT_cons.mpr ⟨?_,ht'⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h
    · exact h.trans (hl a ha)
  have hsub : S ⊆ (t::l).toFinset := by
    intro a ha
    by_cases e : a = t <;> simp [l,e,ha]
  have hm : Measurable (fun ρ => (ρ (s,t),f ρ)) := (measurable_pi_apply _).prodMk hf
  have hp : Uses (s::t::l).toFinset (fun ρ => (ρ (s,t),f ρ)) := by
    intro ρ η he
    exact Prod.ext (he _ (by simp) _ (by simp)) (hu ρ η fun a ha b hb =>
      he _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hsub ha))))
        _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hsub hb)))))
  refine ⟨hm,?_⟩
  rw [(process_partition hs').map hm hp,(process_partition ht').map hf (hu.mono hsub),
    partition,partition,fromCut,step,Measure.map_map hm (measurable_attach _ _)]
  have he := Measure.map_prod_map (clocks (duration s t)) (fromCut t l) measurable_id hf
  rw [Measure.map_id] at he
  rw [he]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (empty_of_before (s := s) (t := t) ht' (Or.inl le_rfl))] with p hρ
  apply Prod.ext
  · change attach s t p.1 p.2 (s,t) = p.1
    simp [attach,hρ]
  · apply hu
    intro a ha b _
    have hx := (h.trans_le (ht a ha)).not_ge
    simp [attach,hx]

theorem clock_law (s t : ℝ) :
    MeasurePreserving (fun ρ : Timeline => ρ (s,t)) process (clocks (duration s t)) := by
  rcases lt_or_ge s t with h|h
  · have hf := future_joint (S := ∅) (f := fun _ => ()) h measurable_const
      (fun _ _ _ => rfl) (by simp)
    have : IsProbabilityMeasure (process.map (fun _ => ())) :=
      (Measure.isProbabilityMeasure_map_iff measurable_const.aemeasurable).mpr inferInstance
    exact measurePreserving_fst.comp hf
  · refine ⟨measurable_pi_apply _,?_⟩
    rw [Measure.map_congr (show (fun ρ : Timeline => ρ (s,t)) =ᵐ[process]
      fun _ => empty from inactive h),Measure.map_const,measure_univ,one_smul,
      duration,Real.toNNReal_of_nonpos (sub_nonpos.mpr h),clocks_zero]

end
end KPZ.Intervals
