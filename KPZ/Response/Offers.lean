module

public import KPZ.Response.PriceSum
public import KPZ.Depth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' : Type*}

def pricedMax (F : ℤ → Ω → ℝ) (I : Finset ℤ) (hI : I.Nonempty)
    (p : ℤ → ℝ) (ω : Ω) : ℝ :=
  I.sup' hI fun i => F i ω + p i

theorem le_pricedMax (F : ℤ → Ω → ℝ) {I : Finset ℤ} {i : ℤ} (hi : i ∈ I)
    (p : ℤ → ℝ) (ω : Ω) : F i ω + p i ≤ pricedMax F I ⟨i,hi⟩ p ω :=
  Finset.le_sup' (fun j => F j ω + p j) hi

theorem pricedMax_le (F : ℤ → Ω → ℝ) {I : Finset ℤ} (hI : I.Nonempty)
    (p : ℤ → ℝ) (ω : Ω) {a : ℝ} (h : ∀ i ∈ I, F i ω + p i ≤ a) :
    pricedMax F I hI p ω ≤ a :=
  Finset.sup'_le hI _ h

theorem pricedMax_sub (F : ℤ → Ω → ℝ) {I : Finset ℤ} (hI : I.Nonempty)
    (p : ℤ → ℝ) (ω : Ω) (a : ℝ) :
    pricedMax F I hI (fun i => p i - a) ω = pricedMax F I hI p ω - a := by
  simp only [pricedMax,sub_eq_add_neg,Finset.sup'_add,add_assoc]

def raised (I : Finset ℤ) (p : ℤ → ℝ) (j : ℤ) (c : ℝ) (i : ℤ) :=
  if i = j then if j ∈ I then max (p j) c else c else p i

/-- A second offer at a site keeps the larger price. -/
theorem pricedMax_raised (F : ℤ → Ω → ℝ) {I : Finset ℤ} (hI : I.Nonempty)
    (p : ℤ → ℝ) (ω : Ω) (j : ℤ) (c : ℝ) :
    pricedMax F (insert j I) (Finset.insert_nonempty _ _) (raised I p j c) ω =
      max (F j ω + c) (pricedMax F I hI p ω) := by
  apply le_antisymm
  · apply pricedMax_le
    intro i hi
    by_cases hij : i = j
    · subst i
      simp only [raised,↓reduceIte]
      split
      next hj =>
        rw [add_max]
        exact max_le ((le_pricedMax F hj p ω).trans (le_max_right _ _)) (le_max_left _ _)
      next => exact le_max_left _ _
    · rw [raised,ite_eq_right hij]
      exact (le_pricedMax F ((Finset.mem_insert.mp hi).resolve_left hij) p ω).trans
        (le_max_right _ _)
  · apply max_le
    · apply le_trans _ (le_pricedMax F (Finset.mem_insert_self j I) (raised I p j c) ω)
      apply add_le_add_right
      by_cases hj : j ∈ I <;> simp [raised,hj]
    · apply pricedMax_le
      intro i hi
      apply le_trans _ (le_pricedMax F (Finset.mem_insert_of_mem hi) (raised I p j c) ω)
      apply add_le_add_right
      by_cases hij : i = j
      · subst i
        simp [raised,hi]
      · simp [raised,hij]

variable [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  {F : ℤ → Ω → ℝ} {G : ℤ → Ω' → ℝ} {R : ℕ} {ε : ℝ}

structure PriceComparison (μ : Measure Ω) (F : ℤ → Ω → ℝ)
    (ν : Measure Ω') (G : ℤ → Ω' → ℝ) (R : ℕ) (ε : ℝ) : Prop where
  left : ∀ i, Integrable (F i) μ
  right : ∀ i, Integrable (G i) ν
  close : ∀ I : Finset ℤ, I ⊆ window 0 R → ∀ hI : I.Nonempty, ∀ p : ℤ → ℝ,
    |(∫ ω, pricedMax F I hI p ω ∂μ) - ∫ ω, pricedMax G I hI p ω ∂ν| ≤ ε

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pricedMax_integrable (hF : ∀ i, Integrable (F i) μ)
    {I : Finset ℤ} (hI : I.Nonempty) (p : ℤ → ℝ) : Integrable (pricedMax F I hI p) μ := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i s hi ih =>
    have h := (hF i).add (integrable_const (p i))
    unfold pricedMax
    rcases s.eq_empty_or_nonempty with rfl|hs
    · change Integrable (fun ω => ({i} : Finset ℤ).sup' (Finset.singleton_nonempty i) (fun j => F j ω + p j)) μ
      simp only [Finset.sup'_singleton]
      exact h
    · simp only [Finset.sup'_insert hs]
      exact h.sup (ih hs)

private def testPrices (I : Finset ℤ) (p : ℤ → ℝ) (r s : ℤ) (a b c : ℝ) :=
  raised (insert r (insert s I)) (raised (insert s I)
    (raised I (fun i => p i - a) s (-c)) r (-b)) 0 0

omit [IsProbabilityMeasure μ] in
private theorem priceTest_eq (hF : ∀ᵐ ω ∂μ, F 0 ω = 0)
    {I : Finset ℤ} (hI : I.Nonempty) (p : ℤ → ℝ) (r s : ℤ) (a b c : ℝ) :
    priceTest μ (pricedMax F I hI p) (F r) (F s) a b c =
      ∫ ω, pricedMax F (insert 0 (insert r (insert s I))) (Finset.insert_nonempty _ _)
        (testPrices I p r s a b c) ω ∂μ := by
  apply integral_congr_ae
  filter_upwards [hF] with ω hω
  rw [testPrices,pricedMax_raised F (Finset.insert_nonempty _ _),
    pricedMax_raised F (Finset.insert_nonempty _ _),pricedMax_raised F hI,
    pricedMax_sub,hω,add_zero]
  simp only [offer,sub_eq_add_neg]
  ac_rfl

theorem PriceComparison.triple (h : PriceComparison μ F ν G R ε)
    (hF : ∀ᵐ ω ∂μ, F 0 ω = 0) (hG : ∀ᵐ ω ∂ν, G 0 ω = 0)
    {I : Finset ℤ} (hI : I.Nonempty) (hs : I ⊆ window 0 R)
    (p : ℤ → ℝ) {r s : ℤ} (hr : r ∈ window 0 R) (hs' : s ∈ window 0 R) :
    PricesClose μ (pricedMax F I hI p) (F r) (F s) ν (pricedMax G I hI p) (G r) (G s) ε := by
  refine ⟨⟨pricedMax_integrable h.left hI p,h.left r,h.left s⟩,
    ⟨pricedMax_integrable h.right hI p,h.right r,h.right s⟩,?_⟩
  intro a b c
  rw [priceTest_eq hF,priceTest_eq hG]
  apply h.close
  exact Finset.insert_subset (by simp [mem_window])
    (Finset.insert_subset hr (Finset.insert_subset hs' hs))

end Response

end
end KPZ
