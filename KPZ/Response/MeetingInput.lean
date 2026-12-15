module

public import KPZ.Response.LocalExchange
public import KPZ.Encounter.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

/-- The second part of the encounter estimate in §29.  The two
thresholds for the slack are chosen before the depth of the windows. -/
def MeetingInput : Prop :=
  ∀ ⦃ρ lower D₀ : ℝ⦄, 0 < ρ → ρ < 1 → 0 < lower → 1 ≤ D₀ →
  ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ w₀ : ℝ, 0 < w₀ →
  ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ ξ ∧ ∃ d H : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < H ∧
    ∀ b : ℝ, ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → N ≤ n^2 →
    ∀ e : Experiment, ∀ gap : ℝ, e.Admissible ⌊(n:ℝ)^2⌋₊ gap → 0 < gap →
    ∀ {D M : ℕ} (g : Grid D M), lower*log n ≤ M →
    (∀ i, n^(1-ρ/2) ≤ 2^g.level i) → (∀ i, (2:ℝ≥0)^g.level i ≤ n^(1-ρ/4)) →
    ∀ S : Set ℝ, S.Countable → (∀ q : ℚ, (q:ℝ) ∈ S) →
    ∃ G : Set Sample, MeasurableSet G ∧ (mass e N).real Gᶜ ≤ H*(n:ℝ)^(-2*d) ∧
      ∀ q ∈ G, ∀ τ : ℝ, KPZ.Encounter.Bulk e n N ρ τ ((log n)^b) q →
        q ∈ Frequent 40 (fun i => {p | ∀ ⦃J⦄, J = e.A ∨ J = e.B →
          Geometry.Meeting (Band.cuts S) p.2 p.1 N (2^g.level i) D₀ ξ ξ' w₀ J})

end Shell

end Coordinates

end Response

end
end KPZ
