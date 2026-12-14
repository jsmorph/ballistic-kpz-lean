module

public import KPZ.Response.Offers
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {Ω Ω' Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Ω'} {κ : Measure Λ}
  {F : ℤ → Ω → ℝ} {G : ℤ → Ω' → ℝ} {R : ℕ} {ε : ℝ}

/-- A single list of offers for both profiles, after conditioning on the independent slab. -/
def SameOffers (μ : Measure Ω) (F : ℤ → Ω → ℝ) (ν : Measure Ω') (G : ℤ → Ω' → ℝ)
    (R : ℕ) (X : Ω → ℝ) (U : Ω' → ℝ) : Prop :=
  ∃ I : Finset ℤ, I ⊆ window 0 R ∧ ∃ (hI : I.Nonempty) (p : ℤ → ℝ),
    X =ᵐ[μ] pricedMax F I hI p ∧ U =ᵐ[ν] pricedMax G I hI p

theorem PriceComparison.compare (h : PriceComparison μ F ν G R ε)
    {X : Ω → ℝ} {U : Ω' → ℝ} (hs : SameOffers μ F ν G R X U) :
    |(∫ ω, X ω ∂μ) - ∫ ω, U ω ∂ν| ≤ ε := by
  obtain ⟨I,hi,hI,p,hX,hU⟩ := hs
  rw [integral_congr_ae hX,integral_congr_ae hU]
  exact h.close I hi hI p

theorem priceTest_congr {X X' Y Z : Ω → ℝ} (h : X =ᵐ[μ] X') (a b c : ℝ) :
    priceTest μ X Y Z a b c = priceTest μ X' Y Z a b c := by
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  rw [hω]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]

theorem integral_prod_comparison {X : Ω × Λ → ℝ} {U : Ω' × Λ → ℝ}
    (hX : Integrable X (μ.prod κ)) (hU : Integrable U (ν.prod κ))
    (h : ∀ᵐ l ∂κ, |(∫ ω, X (ω,l) ∂μ) - ∫ ω, U (ω,l) ∂ν| ≤ ε) :
    |(∫ x, X x ∂μ.prod κ) - ∫ u, U u ∂ν.prod κ| ≤ ε := by
  rw [integral_prod_symm _ hX,integral_prod_symm _ hU,
    ← integral_sub hX.integral_prod_right hU.integral_prod_right,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C := ε) ?_)
  · rw [probReal_univ,mul_one]
  · simpa only [Real.norm_eq_abs] using h

theorem PriceComparison.independent (h : PriceComparison μ F ν G R ε)
    {X : Ω × Λ → ℝ} {U : Ω' × Λ → ℝ}
    (hX : Integrable X (μ.prod κ)) (hU : Integrable U (ν.prod κ))
    (hs : ∀ᵐ l ∂κ, SameOffers μ F ν G R (fun ω => X (ω,l)) (fun ω => U (ω,l))) :
    |(∫ x, X x ∂μ.prod κ) - ∫ u, U u ∂ν.prod κ| ≤ ε :=
  integral_prod_comparison hX hU (hs.mono fun _ hl => h.compare hl)

/-- Average the three-coordinate price test over the independent second slab. -/
theorem PriceComparison.independent_triple (h : PriceComparison μ F ν G R ε)
    (hF : ∀ᵐ ω ∂μ, F 0 ω = 0) (hG : ∀ᵐ ω ∂ν, G 0 ω = 0)
    {X : Ω × Λ → ℝ} {U : Ω' × Λ → ℝ}
    (hX : Integrable X (μ.prod κ)) (hU : Integrable U (ν.prod κ))
    (hs : ∀ᵐ l ∂κ, SameOffers μ F ν G R (fun ω => X (ω,l)) (fun ω => U (ω,l)))
    {r s : ℤ} (hr : r ∈ window 0 R) (hs' : s ∈ window 0 R) :
    PricesClose (μ.prod κ) X (F r ∘ Prod.fst) (F s ∘ Prod.fst)
      (ν.prod κ) U (G r ∘ Prod.fst) (G s ∘ Prod.fst) ε := by
  have hy := (h.left r).comp_fst κ
  have hz := (h.left s).comp_fst κ
  have hv := (h.right r).comp_fst κ
  have hw := (h.right s).comp_fst κ
  refine ⟨⟨hX,hy,hz⟩,⟨hU,hv,hw⟩,?_⟩
  intro a b c
  apply integral_prod_comparison (offer_integrable hX hy hz a b c) (offer_integrable hU hv hw a b c)
  filter_upwards [hs] with l hl
  obtain ⟨I,hi,hI,p,hX',hU'⟩ := hl
  have hh := (h.triple hF hG hI hi p hr hs').close a b c
  rw [← priceTest_congr hX',← priceTest_congr hU'] at hh
  exact hh

end Response

end
end KPZ
