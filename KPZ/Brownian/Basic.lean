module

public import KPZ.Profiles.Interpolation
public import KPZ.Response.Brownian

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

/-- Two-sided Brownian motion, pinned at zero, with variance rate D. -/
structure Law (σ : LineLaw) (D : ℝ≥0) : Prop where
  gaussian : IsGaussianProcess (fun x : ℝ => fun f : Line => f x) (σ : Measure Line)
  centered : ∀ x : ℝ, (∫ f, f x ∂(σ : Measure Line)) = 0
  cov : ∀ x y : ℝ, covariance (fun f => f x) (fun f => f y) (σ : Measure Line) =
    (D:ℝ)/2 * (|x| + |y| - |x-y|)

end
end KPZ.Brownian
