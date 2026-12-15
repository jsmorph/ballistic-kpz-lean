module

public import KPZ.Triangle.Recursion
public import KPZ.Triangle.Integral
public import KPZ.TriangleRSK.Theorem

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}

theorem integral_rsk (n : ℕ) (hu : 0 ≤ u) :
    (∫ x in region n u, exp (-∑ p, x p)) = ∫ x in pattern n u, exp (-alternating x) := by
  obtain ⟨F,hF,h₁,h₂⟩ := rsk n
  rw [← integral_indicator (measurable_region _ _),
    ← integral_indicator (measurableSet_pattern _ _),
    ← hF.integral_comp' ((pattern n u).indicator (fun x => exp (-alternating x)))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have he : F x ∈ pattern n u ↔ x ∈ region n u := h₁ u hu x
  by_cases hx : x ∈ region n u
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx),h₂]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx)]

theorem integral_arms (m : ℕ) (hu : 0 ≤ u) :
    (∫ x in region (2*m) u, exp (-∑ p, x p)) = ∫ x in Ordered m u, (arm u x)^2 :=
  (integral_rsk _ hu).trans (pattern_integral m u)

theorem flat_arms (m : ℕ) (hu : 0 ≤ u) :
    Reference.field.real {z | Reference.flat m z + 4*m ≤ u} =
      ∫ x in Ordered m u, (arm u x)^2 :=
  (flat_integral m u).trans (integral_arms m hu)

end
end KPZ.Triangle
