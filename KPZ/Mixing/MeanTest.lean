module

public import KPZ.Brownian.Basic

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles

/-- The characteristic-function mean test on a pinned continuous profile. -/
def MeanTest (σ : LineLaw) : Prop :=
  ∀ a b : ℝ, a < b → ∀ {ι : Type} [Fintype ι] (l r θ : ι → ℝ),
    (∀ i, l i ≤ a ∧ r i ≤ a) →
    (∫ f, Complex.exp (Complex.I * (↑(∑ i, θ i * (f (r i) - f (l i))) : ℂ)) *
      (↑(f b - f a) : ℂ) ∂(σ : Measure Line)) = 0

end
end KPZ.Mixing
