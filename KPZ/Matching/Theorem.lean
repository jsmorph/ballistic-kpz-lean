module

public import KPZ.Matching.Grid

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

/-- Proposition 30.3 for the dyadic windows of the exchange.
The cylinder radius D₀ and the range K of local estimates depend only
on the modulus.  The gate width w₀ may depend on the first slack ξ. -/
theorem matching (μ : Modulus) (k : ℝ) :
    ∃ D₀ K : ℝ, 1 ≤ D₀ ∧ 1 ≤ K ∧
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1/4 ∧
      ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ ξ → ∀ᶠ d : ℕ in atTop,
      ∃ τ C r : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < C ∧ 0 < r ∧
      ∃ l₀ : ℕ, GridEstimate μ D₀ K ξ ξ' w₀ k τ C r d l₀ := by
  refine ⟨Bounds.D μ,Bounds.K μ,Bounds.D_one μ,Bounds.K_one μ,fun ξ hx hx' => ?_⟩
  obtain ⟨w₀,hw,hw',hs⟩ := Bounds.small μ hx hx'
  refine ⟨w₀,hw,hw',fun ξ' hξ hξ' => ?_⟩
  obtain ⟨A⟩ := hs ξ' hξ hξ'
  filter_upwards [Bounds.ratio_small A] with d hd
  obtain ⟨h⟩ := Bounds.uniform A k hd
  exact ⟨_,_,_,Bounds.ratio_pos d,Bounds.ratio_one d,h.large,
    half_pos h.positive,_,h.grid⟩

end
end KPZ.Matching
