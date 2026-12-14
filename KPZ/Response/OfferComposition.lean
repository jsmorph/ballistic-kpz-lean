module

public import KPZ.Response.Independent

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' : Type*}

private def mergePrices (I J : Finset ℤ) (p q : ℤ → ℝ) (i : ℤ) :=
  if i ∈ I then if i ∈ J then max (p i) (q i) else p i else q i

private theorem pricedMax_union (F : ℤ → Ω → ℝ) {I J : Finset ℤ} (hI : I.Nonempty)
    (hJ : J.Nonempty) (p q : ℤ → ℝ) (ω : Ω) :
    pricedMax F (I ∪ J) hI.inl (mergePrices I J p q) ω =
      max (pricedMax F I hI p ω) (pricedMax F J hJ q ω) := by
  apply le_antisymm
  · apply pricedMax_le
    intro i hi
    by_cases hiI : i ∈ I
    · rw [mergePrices,ite_eq_left hiI]
      split
      next hiJ =>
        rw [add_max]
        exact max_le_max (le_pricedMax F hiI p ω) (le_pricedMax F hiJ q ω)
      next => exact (le_pricedMax F hiI p ω).trans (le_max_left _ _)
    · rw [mergePrices,ite_eq_right hiI]
      exact (le_pricedMax F ((Finset.mem_union.mp hi).resolve_left hiI) q ω).trans
        (le_max_right _ _)
  · apply max_le <;> apply pricedMax_le <;> intro i hi
    · apply le_trans _ (le_pricedMax F (Finset.mem_union_left J hi) (mergePrices I J p q) ω)
      apply add_le_add_right
      by_cases h : i ∈ J <;> simp [mergePrices,hi,h]
    · apply le_trans _ (le_pricedMax F (Finset.mem_union_right I hi) (mergePrices I J p q) ω)
      apply add_le_add_right
      by_cases h : i ∈ I <;> simp [mergePrices,hi,h]

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  {F : ℤ → Ω → ℝ} {G : ℤ → Ω' → ℝ} {R : ℕ} {X Y : Ω → ℝ} {U V : Ω' → ℝ}

theorem SameOffers.max (hx : SameOffers μ F ν G R X U) (hy : SameOffers μ F ν G R Y V) :
    SameOffers μ F ν G R (fun x => max (X x) (Y x)) (fun u => max (U u) (V u)) := by
  obtain ⟨I,hi,hI,p,hX,hU⟩ := hx
  obtain ⟨J,hj,hJ,q,hY,hV⟩ := hy
  refine ⟨I ∪ J,Finset.union_subset hi hj,hI.inl,mergePrices I J p q,?_,?_⟩
  · filter_upwards [hX,hY] with x hx hy
    rw [hx,hy,pricedMax_union _ hI hJ]
  · filter_upwards [hU,hV] with u hu hv
    rw [hu,hv,pricedMax_union _ hI hJ]

theorem SameOffers.add_const (hx : SameOffers μ F ν G R X U) (c : ℝ) :
    SameOffers μ F ν G R (fun x => X x + c) (fun u => U u + c) := by
  obtain ⟨I,hi,hI,p,hX,hU⟩ := hx
  refine ⟨I,hi,hI,fun i => p i - -c,?_,?_⟩
  · filter_upwards [hX] with x h
    rw [h,pricedMax_sub,sub_neg_eq_add]
  · filter_upwards [hU] with u h
    rw [h,pricedMax_sub,sub_neg_eq_add]

/-- Applying a second priced maximum leaves a single common list of offers to the inputs. -/
theorem sameOffers_pricedMax {X : ℤ → Ω → ℝ} {U : ℤ → Ω' → ℝ} {I : Finset ℤ}
    (hI : I.Nonempty) (p : ℤ → ℝ) (h : ∀ i ∈ I, SameOffers μ F ν G R (X i) (U i)) :
    SameOffers μ F ν G R (pricedMax X I hI p) (pricedMax U I hI p) := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i s hi ih =>
    have h₁ := (h i (Finset.mem_insert_self _ _)).add_const (p i)
    unfold pricedMax
    rcases s.eq_empty_or_nonempty with rfl|hs
    · change SameOffers μ F ν G R
        (fun ω => ({i} : Finset ℤ).sup' (Finset.singleton_nonempty i) (fun j => X j ω + p j))
        (fun ω => ({i} : Finset ℤ).sup' (Finset.singleton_nonempty i) (fun j => U j ω + p j))
      simp only [Finset.sup'_singleton]
      exact h₁
    · simp only [Finset.sup'_insert hs]
      exact h₁.max (ih hs fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PriceComparison.evolve {Λ : Type*} [MeasurableSpace Λ] {κ : Measure Λ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] {ε : ℝ} {r : ℕ}
    (h : PriceComparison μ F ν G R ε)
    {X : ℤ → Ω × Λ → ℝ} {U : ℤ → Ω' × Λ → ℝ}
    (hX : ∀ i, Integrable (X i) (μ.prod κ)) (hU : ∀ i, Integrable (U i) (ν.prod κ))
    (hs : ∀ᵐ l ∂κ, ∀ i ∈ window 0 r,
      SameOffers μ F ν G R (fun ω => X i (ω,l)) (fun ω => U i (ω,l))) :
    PriceComparison (μ.prod κ) X (ν.prod κ) U r ε := by
  refine ⟨hX,hU,?_⟩
  intro I hi hI p
  apply h.independent (pricedMax_integrable hX hI p) (pricedMax_integrable hU hI p)
  filter_upwards [hs] with l hl
  exact sameOffers_pricedMax (X := fun i ω => X i (ω,l)) (U := fun i ω => U i (ω,l))
    hI p (fun i hi' => hl i (hi hi'))

end Response

end
end KPZ
