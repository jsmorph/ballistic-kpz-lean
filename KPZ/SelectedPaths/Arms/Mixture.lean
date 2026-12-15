module

public import KPZ.SelectedPaths.Arms.Distribution

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open ProbabilityTheory

variable {g : Grid} {c : Setup} {ι : Type*} {I : ι → ℤ}

theorem phase_pairs (g : Grid) (hd : Pairwise fun i j => 2000 < |I i-I j|) :
    iIndepFun (fun i => fun θ => (θ (I i),θ (I i+1))) (phases g) := by
  classical
  let S (i : ι) : Set ℤ := {I i,I i+1}
  have hS : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    have h := hd hij
    refine Set.disjoint_left.mpr fun n hi hj => ?_
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases lt_abs.mp h with h|h <;> omega
  let f (i : ι) (v : S i → Fin g.rows) :=
    (v ⟨I i,by simp [S]⟩,v ⟨I i+1,by simp [S]⟩)
  have hi : iIndepFun (fun i θ (n : S i) => θ n.val) (phases g) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s E
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hnot ih =>
      intro he
      have he' (j : ι) (hj : j ∈ s) := he j (Finset.mem_insert_of_mem hj)
      let U := ⋃ j : s, S j.val
      have hd' : Disjoint (S i) U :=
        Set.disjoint_iUnion_right.mpr fun j => hS (by rintro rfl; exact hnot j.property)
      let read (j : s) (v : U → Fin g.rows) (x : S j.val) := v ⟨x,Set.mem_iUnion.mpr ⟨j,x.property⟩⟩
      let F := ⋂ j : s, read j ⁻¹' E j.val
      have hf : MeasurableSet F := MeasurableSet.iInter fun j =>
        (he' _ j.property).preimage (Measurable.of_eval fun _ => measurable_pi_apply _)
      have ht : (fun (ω : ℤ → Fin g.rows) (x : U) => ω x.val) ⁻¹' F =
          ⋂ j ∈ s, (fun (ω : ℤ → Fin g.rows) (x : S j) => ω x.val) ⁻¹' E j := by
        unfold F
        rw [Set.preimage_iInter,Set.iInter_subtype]
        rfl
      rw [Finset.set_biInter_insert,Finset.prod_insert hnot,← ih he',← ht]
      have hi := (independent_phases g).indepFun_set _ _ hd' (fun _ => measurable_pi_apply _)
      exact hi.measure_inter_preimage_eq_mul _ _
        (he i (Finset.mem_insert_self _ _)) hf
  exact hi.comp f fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem mixture {Ω Θ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace α] [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {z : ι → Θ → α} {Y : ι → α → Ω → β}
    (hz : ∀ i, Measurable (z i)) (hi : iIndepFun z ν)
    (hy : ∀ i a, Measurable (Y i a))
    (h : ∀ a : ι → α, iIndepFun (fun i => Y i (a i)) μ) :
    iIndepFun (fun i => fun w : Θ × Ω => Y i (z i w.1) w.2) (ν.prod μ) := by
  have hm (i) : Measurable (fun w : Θ × Ω => Y i (z i w.1) w.2) := by
    have hm' : Measurable (fun v : α × Ω => Y i v.1 v.2) :=
      measurable_from_prod_countable_right (hy i)
    exact hm'.comp (((hz i).comp measurable_fst).prodMk measurable_snd)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E hE
  let f (i) (a) := μ (Y i a ⁻¹' E i)
  have hf (i) : Measurable (f i) := measurable_of_countable _
  rw [Measure.prod_apply (s.measurableSet_biInter fun i h => (hE _ h).preimage (hm i))]
  have he (θ : Θ) : μ (Prod.mk θ ⁻¹' ⋂ i ∈ s,
      (fun w : Θ × Ω => Y i (z i w.1) w.2) ⁻¹' E i) = ∏ i ∈ s, f i (z i θ) := by
    simp only [Set.preimage_iInter]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h fun i => z i θ) s hE
  simp_rw [he]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun s _ (hi.comp f hf)
    (fun i => (hf i).comp (hz i))).trans ?_
  exact Finset.prod_congr rfl fun i h => (Measure.prod_apply ((hE _ h).preimage (hm i))).symm

end
end KPZ.SelectedPaths.Arms
