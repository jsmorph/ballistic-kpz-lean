module

public import KPZ.Schur.Theorem
public import KPZ.Triangle.Split
public import KPZ.SchurGram.Finite

@[expose] public section

namespace KPZ.Schur

open MeasureTheory Real Matrix Set Triangle
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

theorem finite (m : ℕ) (hu : 0 ≤ u) :
    (∫ x in region (2*m) u, exp (-∑ p, x p)) = (1 - block m u).det := by
  rw [integral_arms m hu,← reflected_det m hu]
  exact setIntegral_congr_fun (measurable_ordered _ _) fun _ hx => congrArg (· ^ 2) (arm_det hx)

theorem flat_cdf (m : ℕ) (hu : 0 ≤ u) :
    Reference.field.real {z | Reference.flat m z + 4*m ≤ u} = (1 - block m u).det :=
  (flat_integral _ _).trans (finite m hu)

end
end KPZ.Schur
