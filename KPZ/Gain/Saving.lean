module

public import KPZ.Gain.Growth
public import KPZ.Gain.Estimate

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
open scoped NNReal BigOperators
open Calibration Fields Intervals Comparison.Endpoint

variable {s t : ℝ≥0} {x y : ℤ} {M n i : ℕ} {A r C p : ℝ}

def ResamplingBound : Prop :=
  ∀ a : ℝ, 0 < a → ∃ L α : ℝ, 0 < L ∧ 0 < α ∧ ∀ d : ℝ, 0 < d →
    ∃ M : ℕ, 0 < M ∧ ∃ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ≥0 in atTop, ∀ k : ℝ, 0 < k →
      variance (spatialAverage s (n*s) M) (clocks (n*s)) ≤
        2 * (a * n + (exp k * (4 * (d * n)) + (4 / α) * (2 * L * n) / k))

theorem saving (h : ResamplingBound) : VarianceSaving := by
  intro ε hε
  obtain ⟨L,α,hL,hα,h⟩ := h (ε/6) (by positivity)
  let k := (4/α)*(2*L)/(ε/6)
  have hk : 0 < k := by unfold k; positivity
  let d := ε/6/(4 * exp k)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM,h⟩ := h d hd
  refine ⟨M,hM,h.mono fun n hn => hn.mono fun s hs => (hs k hk).trans_eq ?_⟩
  have ek : (4 / α) * (2 * L) / k = ε/6 := by
    apply (div_eq_iff hk.ne').mpr
    unfold k
    rw [mul_div_cancel₀ _ (by positivity)]
  have ed : d * (4 * exp k) = ε/6 := div_mul_cancel₀ _ (by positivity)
  linear_combination 2 * (n:ℝ) * ek + 2 * (n:ℝ) * ed

theorem upper (h : ResamplingBound) : Response.BetaUpperGrowth := growth (saving h)

end
end KPZ.Gain
