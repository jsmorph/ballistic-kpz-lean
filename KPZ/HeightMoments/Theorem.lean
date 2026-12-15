module

public import KPZ.HeightMoments.Upper
public import KPZ.HeightMoments.Mean

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Intervals ProbabilityTheory Real

theorem vertical_score (t : ℝ≥0) :
    ∀ᵐ ω ∂clocks t, ∃ k : ℕ, passageScore 0 0 ω = ↑k ∧ vertical ω = k := by
  filter_upwards [finite_depth t] with ω h
  have h₀ := (Reversal.score_threshold (y := 0) (k := 0) (h 0)).mpr ⟨∅,Leg.wait _ _⟩
  obtain ⟨k,hk,_⟩ := score_above h₀
  exact ⟨k,hk,score0_eq hk⟩

theorem flat_law (t : ℝ≥0) :
    IdentDistrib (fun ω => (height 0 ω : ℝ)) free (clocks t) (clocks t) :=
  (show IdentDistrib (height 0) (seed 0) (clocks t) (clocks t) from
    ⟨(measurable_height _).aemeasurable,(measurable_seed _).aemeasurable,duality _ _⟩).comp
    (show Measurable (fun k : ℕ => (k:ℝ)) from .of_discrete)

/-- The estimates in (cr-moments) for both endpoints and every score between them. -/
theorem moments (hu : Response.BetaUpperGrowth) :
    ∃ c C z : ℝ, 0 < c ∧ 0 < C ∧ 0 < z ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
      (speed*t-(∫ ω, X ω ∂clocks t)) ∈ Set.Icc (c*beta t) (C*beta t) ∧
      variance X (clocks t) ∈ Set.Icc (c*beta t^2) (C*beta t^2) ∧
      Integrable (weight z t X) process ∧ (∫ ξ, weight z t X ξ ∂process) ≤ C := by
  obtain ⟨a,ha,h₁⟩ := mean_lower hu
  obtain ⟨A,hA,h₂⟩ := mean_upper
  obtain ⟨b,hb,h₃⟩ := variance_lower
  obtain ⟨B,hB,h₄⟩ := variance_upper
  obtain ⟨z,D,hz,hD,h₅⟩ := joint_exponential
  refine ⟨min a b,max A (max B D),z,lt_min ha hb,hA.trans_le (le_max_left _ _),hz,
    fun t ht X hX => ?_⟩
  have hβ := (beta_pos t).le
  exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hβ).trans (h₁ t ht X hX),
    (h₂ t ht X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ)⟩,
    ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h₃ t ht X hX),
    (h₄ t ht X hX).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))⟩,
    (h₅ t ht X hX).1,(h₅ t ht X hX).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end
end KPZ.HeightMoments
