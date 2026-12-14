module

public import KPZ.StripGrid
public import KPZ.TiltDual

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

def FastStrip (b m : ℝ) : Prop :=
  ∀ R C ε q : ℝ, 0 < R → 0 < C → 0 < ε → 0 < q →
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C * s^3 →
      ∀ τ : ℝ≥0, 1/2 ≤ (τ : ℝ) → τ ≤ 1 →
        stripProb τ n 0 (b*τ) (R*s)
          (fastSet 0 (b*τ) (R*s) (-m) ((profile b - m*b) * (n*τ : ℝ) + ε*s) n) < q

def crossingChance (b K : ℝ) (s n : ℕ) : ℝ :=
  stripProb 1 n 0 b (8*s) (rareSet 0 b K s n)

def FirstRare (b K p : ℝ) (s L : ℕ) : Prop :=
  1 ≤ L ∧ crossingChance b K s L ≤ p ∧ ∀ n : ℕ, 1 ≤ n → n < L → p < crossingChance b K s n

theorem crossingChance_eq {B : Box} {b K : ℝ} {s n : ℕ} (hB : Covers B 0 b (8*s) n) :
    crossingChance b K s n = (grid 1 n).real {ω | RareTest b K s (slices ω B)} :=
  stripProb_rare _ hB

end
end KPZ
