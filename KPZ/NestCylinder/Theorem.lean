module

public import KPZ.NestCylinder.Exterior

@[expose] public section

namespace KPZ

namespace Response

open Intervals

namespace Coordinates

namespace Nest

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration

/-- Conditional meeting and diameter estimates for absolute subintervals.
The exterior event in `Rare` may inspect all tiles outside this rectangle. -/
theorem slice_rare {D ε : ℝ} (hD : 0 ≤ D) (A : ℝ) (u : Option ℝ)
    (hu : ∀ w ∈ u, 0 < w) (he : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ (N : ℝ≥0) (J : Prizes) (a b : ℝ),
      0 ≤ a → b ≤ N → b-a = r → (∃ k : ℤ, a = k) → (∃ k : ℤ, b = k) →
      ∀ (c : ℤ) (B E : Box), Cylinder.InBand B r c D → Cylinder.margin r B E →
      ∀ L : ℝ, 0 < L → L ≤ σ*beta r →
        Rare (rectangle a b E)
          (SliceFault N J a b B (A*beta r) L (u.map (·*spatialWidth r))) (ENNReal.ofReal ε) := by
  obtain ⟨σ,hσ,h⟩ := test_small hD A u hu he
  refine ⟨σ,hσ,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with r hr hs N J a b ha hb ht hai hbi c B E hB hE L hL hl
  have hBE : B ⊆ E := fun x hx => hE x hx x (by simpa using (spatialWidth_pos hr).le)
  have hm := slice_measurable N J a b B (A*beta r) L (u.map (·*spatialWidth r))
  refine ⟨hm,?_⟩
  intro U hU hd
  rw [← Coarse.prob_integral hm hU hd,← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae (slice_prob ha hb ht hai hbi hBE
    (fun P => hs c B E hB hE P L hL hl)))

end
end Nest

end Coordinates

end Response

end KPZ
