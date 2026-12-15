module

public import KPZ.Response.FiniteOrder

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Transport

variable {X ι : Type} [MeasurableSpace X] {μ ν : ProbabilityMeasure X} {f : ι → X → ℕ}

def Dominates (μ ν : ProbabilityMeasure X) (f : ι → X → ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (d : J → ι) (U : Set (J → ℕ)), IsUpperSet U →
    (μ : Measure X).real {x | (fun j => f (d j) x) ∈ U} ≤
      (ν : Measure X).real {x | (fun j => f (d j) x) ∈ U}

theorem Dominates.cut (h : Dominates μ ν f) (hf : ∀ i, Measurable (f i))
    (I : Finset (ι × ℕ)) :
    ∃ ρ ∈ couplings μ ν, ∀ᵐ z ∂(ρ : Measure (X × X)),
      ∀ i ∈ I, i.2 ≤ f i.1 z.1 → i.2 ≤ f i.1 z.2 := by
  classical
  let d : I → ι := fun i => i.val.1
  let counts : X → (I → ℕ) := fun x i => f (d i) x
  let cut : (I → ℕ) → (I → Fin 2) := fun u i => if i.val.2 ≤ u i then 1 else 0
  have hc : Monotone cut := by
    intro u v huv i
    dsimp only [cut]
    by_cases hu : i.val.2 ≤ u i
    · rw [ite_eq_left hu,ite_eq_left (hu.trans (huv i))]
    · rw [ite_eq_right hu]
      exact Fin.zero_le _
  have hm : Measurable (cut ∘ counts) :=
    (measurable_of_countable cut).comp (Measurable.of_eval fun i => hf (d i))
  have hu (A : Set (I → Fin 2)) (ha : IsUpperSet A) : IsUpperSet (cut ⁻¹' A) :=
    fun _ _ hxy hx => ha (hc hxy) hx
  obtain ⟨ρ,hρ,hh⟩ := finite_order (μ := μ) (ν := ν) hm (fun A ha => h I d _ (hu A ha))
  refine ⟨ρ,hρ,hh.mono fun z hz i hi ht => ?_⟩
  have hi' : (if i.2 ≤ f i.1 z.1 then (1:Fin 2) else 0) ≤
      (if i.2 ≤ f i.1 z.2 then (1:Fin 2) else 0) := hz ⟨i,hi⟩
  by_contra he
  rw [ite_eq_left ht,ite_eq_right he] at hi'
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hi'

/-- Strassen's theorem for a countable family of continuous natural-valued
observations of a Polish space. -/
theorem Dominates.couple [Countable ι] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (h : Dominates μ ν f) (hf : ∀ i, Continuous (f i)) :
    ∃ ρ ∈ couplings μ ν, ∀ᵐ z ∂(ρ : Measure (X × X)), ∀ i, f i z.1 ≤ f i z.2 := by
  let A := fun (i : ι × ℕ) => {z : X × X | i.2 ≤ f i.1 z.1 → i.2 ≤ f i.1 z.2}
  have ha (i : ι × ℕ) : IsClosed (A i) := by
    have h₀ : IsClosed {p : ℕ × ℕ | i.2 ≤ p.1 → i.2 ≤ p.2} := isClosed_discrete _
    exact h₀.preimage (((hf i.1).comp continuous_fst).prodMk ((hf i.1).comp continuous_snd))
  obtain ⟨ρ,hρ,hz⟩ := compactness (μ := μ) (ν := ν) ha (h.cut (fun i => (hf i).measurable))
  exact ⟨ρ,hρ,hz.mono fun z he i => he (i,f i z.1) le_rfl⟩

end Transport

end Response

end
end KPZ
