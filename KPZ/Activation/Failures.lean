module

public import KPZ.Activation.Squares

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {A B : Set Inputs} {q p : ℝ}
variable {k m : ℕ} {R : Fin k → Fin m → Set Point} {E : Fin k → Fin m → Set Inputs}
  {M δ : ℝ}

namespace Squares

variable (h : Squares Λ S R E p)
include h

theorem miss_leg (v : Fin k → Fin m) (hb : Event T B)
    (hd : ∀ i, Disjoint (R i (v i)) T) (he : (inputs Λ).real B ≤ δ) :
    (inputs Λ).real (chosen E v ∩ B) ≤ δ * p^k := by
  have hc := Event.intersection (fun i => h.events i (v i))
  change Event _ (chosen E v) at hc
  rw [hc.prob_inter hb (disjoint_iUnion_left.mpr hd),mul_comm,h.chosen_prob]
  rw [← h.chosen_prob v]
  exact mul_le_mul_of_nonneg_right he measureReal_nonneg

theorem miss_attach (v : Fin k → Fin m) (i : Fin k)
    (hb : Event T B) (hd : ∀ j, j ≠ i → Disjoint (R j (v j)) T)
    (he : (inputs Λ).real B ≤ δ * p) :
    (inputs Λ).real (chosen E v ∩ B) ≤ δ * p^k := by
  let U := ⋃ j : {j // j ≠ i}, R j.val (v j.val)
  let C := ⋂ j : {j // j ≠ i}, E j.val (v j.val)
  have hu : Event U C := Event.intersection fun j => h.events j.val (v j.val)
  have hu₁ : Disjoint U (R i (v i)) := by
    refine disjoint_iUnion_left.mpr fun j =>
      h.separate (i := (j.val,v j.val)) (j := (i,v i)) ?_
    exact fun he => j.property (congrArg Prod.fst he)
  have hu₂ : Disjoint U T := disjoint_iUnion_left.mpr fun j => hd j.val j.property
  have eq : chosen E v = C ∩ E i (v i) := by
    ext ω
    simp only [chosen,C,mem_iInter,mem_inter_iff]
    refine ⟨fun h => ⟨fun j => h j.val,h i⟩,fun h j => ?_⟩
    by_cases hj : j = i
    · simpa [hj] using h.2
    exact h.1 ⟨j,hj⟩
  have ht := h.chosen_prob v
  rw [eq,hu.prob_inter (h.events _ _) hu₁,h.prob] at ht
  have hs : chosen E v ∩ B ⊆ C ∩ B := by
    rw [eq]
    exact fun _ hx => ⟨hx.1.1,hx.2⟩
  apply (measureReal_mono hs).trans
  rw [hu.prob_inter hb hu₂,← ht]
  exact (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans_eq (by ring)

theorem miss (v : Fin k → Fin m)
    {D : Fin k → Set Inputs} {U : Fin k → Set Point}
    (hb : Event T B) (hd : ∀ i, Disjoint (R i (v i)) T) (he : (inputs Λ).real B ≤ δ)
    (hf : ∀ i, Event (U i) (D i))
    (hu : ∀ i j, j ≠ i → Disjoint (R j (v j)) (U i))
    (hm : ∀ i, (inputs Λ).real (D i) ≤ δ * p)
    (hs : ∀ ω, (∀ i, ω ∈ E i (v i)) → ω ∉ B → (∀ i, ω ∉ D i) → ω ∈ A) :
    (inputs Λ).real (chosen E v ∩ Aᶜ) ≤ ((k:ℝ)+1) * δ * p^k := by
  have hx : chosen E v ∩ Aᶜ ⊆ (chosen E v ∩ B) ∪ ⋃ i, (chosen E v ∩ D i) := by
    rintro ω ⟨hw,ha⟩
    by_cases hb : ω ∈ B
    · exact Or.inl ⟨hw,hb⟩
    right
    by_contra hn
    exact ha (hs ω (mem_iInter.mp hw) hb fun i hi => hn (mem_iUnion.mpr ⟨i,hw,hi⟩))
  refine (measureReal_mono hx).trans ((measureReal_union_le _ _).trans ((add_le_add
    (h.miss_leg v hb hd he) ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ => h.miss_attach v i (hf i) (hu i) (hm i)))).trans_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Squares

end
end KPZ.Activation
