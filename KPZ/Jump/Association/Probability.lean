module

public import KPZ.Jump.Gap.Smear

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν₀ : Measure Ξ} [IsProbabilityMeasure ν₀]

theorem indicator_test {S : Set Ω} (hs : MeasurableSet S) :
    Test 1 (S.indicator (1 : Ω → ℝ)) := by
  refine ⟨measurable_const.indicator hs,fun x => ?_⟩
  by_cases hx : x ∈ S <;> simp [hx]

theorem partial_test (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set (Ω × Ξ)}
    (hs : MeasurableSet S) :
    Test 1 (fun y => μ.real {x | (x,y) ∈ S}) := by
  have he (y : Ξ) : (∫ x, S.indicator (1 : Ω × Ξ → ℝ) (x,y) ∂μ) = μ.real {x | (x,y) ∈ S} :=
    integral_indicator_one (hs.preimage (measurable_id.prodMk measurable_const))
  have hi := (indicator_test hs).integrate_left μ
  simp_rw [he] at hi
  exact hi

theorem probability_left {S : Set (Ω × Ξ)} (hs : MeasurableSet S) :
    (μ.prod ν₀).real S = ∫ y, μ.real {x | (x,y) ∈ S} ∂ν₀ := by
  rw [← integral_indicator_one hs,integral_prod_symm _ ((indicator_test hs).integrable _)]
  apply integral_congr_ae
  filter_upwards with y
  exact integral_indicator_one (hs.preimage (measurable_id.prodMk measurable_const))

theorem probability_right {S : Set (Ω × Ξ)} (hs : MeasurableSet S) :
    (μ.prod ν₀).real S = ∫ x, ν₀.real {y | (x,y) ∈ S} ∂μ := by
  rw [← integral_indicator_one hs,integral_prod _ ((indicator_test hs).integrable _)]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_indicator_one (hs.preimage (measurable_const.prodMk measurable_id))

end
end KPZ.Jump
