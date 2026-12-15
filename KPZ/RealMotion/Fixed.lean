module

public import KPZ.RealMotion.Far

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

/-- Fixed-interval shape and reachability estimates, with the same
error bound available at either endpoint. -/
def Fixed (q ε M C p c : ℝ) (t : ℝ≥0) (r : ℝ) (ω : Slice) :=
  ∀ i o : ℤ, |(i:ℝ)| ≤ M*t → |(o:ℝ)| ≤ M*t →
    (|(o:ℝ)-i| ≤ q*t → passageScore i o ω ≠ ⊥ ∧
      ∀ k : ℤ, k = i ∨ k = o → |Q0 t i o ω - shapeCost t i o| ≤
        ε*shapeCost t i o + C*localWeight t r k^p*beta t) ∧
    (q*t < |(o:ℝ)-i| → passageScore i o ω ≠ ⊥ →
      c*((t:ℝ)+|(o:ℝ)-i|) ≤ Q0 t i o ω)

/-- First part of Proposition 19.2 with δ = 1/2. -/
theorem fixed (hq : Cone q) (he : 0 < ε) (he' : ε ≤ 1) (hM : 0 < M) :
    ∃ D p c : ℝ, 1 ≤ D ∧ 1 ≤ p ∧ 0 < c ∧ ∀ t : ℝ≥0, 1 ≤ t →
      ∀ r : ℝ, 1 ≤ r → r ≤ √(t:ℝ) → ∀ b : ℤ, Except (clocks t) (D*exp (-r))
        (fun ω => Fixed q ε M D p c t r (relabel (Equiv.addRight b) ω)) := by
  obtain ⟨C,p,hC,hp,h⟩ := uniform hq he he'
  obtain ⟨B,hB,h'⟩ := cones hq hM
  let D := max (C+B) (C*(3:ℝ)^p)
  have hD : C+B ≤ D := le_max_left _ _
  refine ⟨D,p,slope q M,(show 1 ≤ C+B by linarith).trans hD,hp,slope_pos hq hM,?_⟩
  intro t ht r hr hr' b
  apply Except.pull _ (relabel_clocks (Equiv.addRight b) t)
  apply (((h t ht r hr).and (h' t ht r hr')).mono (show C*exp (-r)+B*exp (-r) ≤ D*exp (-r)
    from by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hD (exp_pos _).le)).imp
  rintro ω ⟨h₁,h₂⟩ i o hi ho
  have ht' := zero_lt_one.trans_le ht
  refine ⟨fun hz => ?_,far h₂ hq hM ht' hi ho⟩
  have hg := (h₂ i (range_mem hi) o (range_mem ho)).1 hz
  refine ⟨hg,fun k hk => ?_⟩
  have hw := spatialWidth_pos ht'
  have hx : 0 ≤ localWeight t r k := add_nonneg (zero_le_one.trans hr) (log_two_add (by positivity))
  exact (Uniform.accurate h₁ ht hr hk hz hg).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (rpow_nonneg hx p)) (beta_pos t).le))

end
end KPZ.RealMotion
