module

public import KPZ.Fields.RoadBand
public import KPZ.Fields.InitialGrowth

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Separation Calibration Road

/-- The §17 scale conclusions on choosing the dyadic envelope exponent after
the anti-concentration and price comparison exponents. -/
theorem from_prices {a : PriceScales} {b C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hd : PriceData a b C D)
    (hm : ∀ α : ℝ, 0 < α → α < 1/2 → MeanBound α)
    (ht : ∀ α : ℝ, 0 < α → α < 1/2 → Turns α)
    (hu : ∀ α : ℝ, 0 < α → α < 1/2 → RoadUpper a α)
    (hl : ∀ α : ℝ, 0 < α → α < 1/2 → RoadLower a α) :
    BetaGrowth ∧ AngularContraction ∧
      ∃ α K : ℝ, 0 < α ∧ α < 1/2 ∧ 1 ≤ K ∧
        ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) := by
  obtain ⟨η,hη,hi⟩ := initial_growth (power_of_data hd)
  have hk := bandExponent_pos (comparisonExponent_pos a hC hD)
  obtain ⟨α,hα,h⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2) (lt_min hη hk))
  obtain ⟨hα',h⟩ := lt_min_iff.mp h
  obtain ⟨hi',hk'⟩ := lt_min_iff.mp h
  have hb := band_growth hα'.le hC hD hd (hu α hα hα') (hl α hα hα')
  obtain ⟨hβ,ha,K,hK,h⟩ := regularity hα (by linarith) hi' hk' (hi α (hm α hα hα'))
    (ht α hα hα') hb
  exact ⟨hβ,ha,α,K,hα,hα',hK,h⟩

theorem from_roads {s : ℝ} {M Λ₀ : ℕ} (hs : Parameters s M)
    (hi : ∃ K : ℝ, 200 ≤ K ∧ ∀ᶠ Λ : ℕ in atTop, Improvement s M K Λ)
    (hp : TwoPeriods s M Λ₀)
    (hm : ∀ α : ℝ, 0 < α → α < 1/2 → MeanBound α)
    (ht : ∀ α : ℝ, 0 < α → α < 1/2 → Turns α)
    (hu : ∃ R : ℝ, ∀ a : PriceScales, a.s = s → a.M = M → R ≤ a.ratio →
      ∀ α : ℝ, 0 < α → α < 1/2 → RoadUpper a α)
    (hl : ∀ a : PriceScales, a.s = s → a.M = M →
      ∀ α : ℝ, 0 < α → α < 1/2 → RoadLower a α) :
    BetaGrowth ∧ AngularContraction ∧
      ∃ α K : ℝ, 0 < α ∧ α < 1/2 ∧ 1 ≤ K ∧
        ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) := by
  obtain ⟨R,hu⟩ := hu
  obtain ⟨a,_,_,_,he,he',hr,hC,hD,hd⟩ := price_parameters hs hi hp R
  exact from_prices hC hD hd hm ht (hu a he he' hr) (hl a he he')

end Contact

end
end KPZ.Fields
