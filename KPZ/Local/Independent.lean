module

public import KPZ.Local.Region

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road ProbabilityTheory

theorem Uses.iIndep {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {S : ι → Set Point} {F : ∀ i, Inputs → α i} (h : ∀ i, Uses (S i) (F i))
    (hm : ∀ i, Measurable (F i)) (hd : Pairwise (fun i j => Disjoint (S i) (S j))) (Λ : ℕ) :
    iIndepFun F (inputs Λ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hE
    have hE' (j : ι) (hj : j ∈ s) := hE j (Finset.mem_insert_of_mem hj)
    let G : Inputs → ∀ j : s, α j.val := fun ω j => F j.val ω
    let T := ⋃ j : s, S j.val
    have hT : Uses T G := by
      intro ω η he
      exact funext fun j => h _ ω η fun p hp => he p (Set.mem_iUnion.mpr ⟨j,hp⟩)
    have hD : Disjoint (S i) T :=
      Set.disjoint_iUnion_right.mpr fun j => hd (by rintro rfl; exact hi j.property)
    have hg : Measurable G := Measurable.of_eval fun j => hm j.val
    have hI := (h i).independent hT (hm i) hg hD Λ
    let D := ⋂ j : s, Function.eval j ⁻¹' E j.val
    have hM : MeasurableSet D := MeasurableSet.iInter fun j =>
      (hE' j.val j.property).preimage (measurable_pi_apply j)
    have he : G ⁻¹' D = ⋂ j ∈ s, F j ⁻¹' E j := by
      rw [show D = ⋂ j : s, Function.eval j ⁻¹' E j.val by rfl,Set.preimage_iInter,
        Set.iInter_subtype]
      rfl
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih hE',← he]
    exact hI.measure_inter_preimage_eq_mul _ _ (hE i (Finset.mem_insert_self _ _)) hM

end
end KPZ.Local
