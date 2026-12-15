module

public import KPZ.EnvelopeMotion.Estimates

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

def MotionBounds (α : ℝ) :=
  ∀ (T : ℝ≥0) (δ : ℝ), 0 < δ → ∃ L : ℝ≥0, T ≤ L ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ n : ℝ≥0, 1 ≤ n → ∀ r : ℝ, 1 ≤ r → ∀ (b : ℤ) (s : ℝ),
      Except process (C*exp (-r)) fun ρ =>
        Estimates α T δ C n r (slab (L*n) (center b s ρ))

theorem motion_bounds (hc : Comparable α) (ha : 0 ≤ α) (ha' : α ≤ 1) : MotionBounds α := by
  intro T δ hd
  obtain ⟨L,hs⟩ := scales hc ha ha' T
  have hL : 1 ≤ (L:ℝ) := hs.one
  obtain ⟨C,hC,h⟩ := RealMotion.motion (A := size L δ) (hL.trans (le_max_left _ _))
  obtain ⟨D,hD,g⟩ := dominates hL hC
  refine ⟨L,hs.time,D,hC.trans hD,?_⟩
  intro n hn r hr b s
  have hh := h (L*n) (one_le_mul_of_one_le_of_one_le hs.one hn) (L*r) (hs.tail hr)
  have hp : C*exp (-(L*r)) ≤ D*exp (-r) :=
    mul_le_mul hD (exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left
      (zero_le_one.trans hr) hL))) (exp_pos _).le (zero_le_one.trans (hC.trans hD))
  exact ((hh.pull (center_law b s)).mono hp).imp fun _ => estimates hs hd hn hr hC g

end
end KPZ.EnvelopeMotion
