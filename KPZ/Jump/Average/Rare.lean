module

public import KPZ.Jump.Average.Probe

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

namespace Average

open Fixed

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ ψ : Ω → ℂ} {P R₀ : Ω → Prop}

theorem rare_integral (hA : 0 ≤ B) (hC : 0 ≤ C) (hp : Except μ δ P)
    (hr : Except μ ε R₀) (h : ∀ w, ‖φ w‖ ≤ B) (hi : ∀ w, P w → ‖φ w‖ ≤ C)
    (hz : ∀ w, P w → R₀ w → φ w = 0) :
    ‖∫ w, φ w ∂μ‖ ≤ B*δ + C*ε := by
  let S := toMeasurable μ {w | ¬ P w}
  let T := toMeasurable μ {w | ¬ R₀ w}
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have hi₁ := ((indicator_test hs).integrable μ).const_mul B
  have hi₂ := ((indicator_test ht).integrable μ).const_mul C
  refine (norm_integral_le_of_norm_le (hi₁.add hi₂) ?_).trans ?_
  · filter_upwards with w
    simp only [Pi.add_apply]
    have hn (V : Set Ω) : 0 ≤ V.indicator (1 : Ω → ℝ) w :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases h₁ : w ∈ S
    · rw [indicator_of_mem h₁,Pi.one_apply,mul_one]
      exact (h w).trans (le_add_of_nonneg_right (mul_nonneg hC (hn T)))
    have hw : P w := by_contra fun he => h₁ (subset_toMeasurable _ _ he)
    rw [indicator_of_notMem h₁,mul_zero,zero_add]
    by_cases h₂ : w ∈ T
    · rw [indicator_of_mem h₂,Pi.one_apply,mul_one]
      exact hi w hw
    rw [hz w hw (by_contra fun he => h₂ (subset_toMeasurable _ _ he)),norm_zero]
    exact mul_nonneg hC (hn T)
  simp only [Pi.add_apply]
  rw [integral_add hi₁ hi₂,integral_const_mul,integral_const_mul,integral_indicator_one hs,
    integral_indicator_one ht]
  have he : μ.real S ≤ δ := by unfold S;rw [measureReal_def,measure_toMeasurable];exact hp
  have hf : μ.real T ≤ ε := by unfold T;rw [measureReal_def,measure_toMeasurable];exact hr
  exact add_le_add (mul_le_mul_of_nonneg_left he hA) (mul_le_mul_of_nonneg_left hf hC)

theorem agree_mean (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (h : ∀ w, ‖φ w‖ = 1) (g : ∀ w, ‖ψ w‖ = 1)
    (he : Except μ δ (fun w => φ w = ψ w)) :
    ‖(∫ w, φ w ∂μ) - ∫ w, ψ w ∂μ‖ ≤ 2*δ := by
  rw [← integral_sub hφ hψ]
  have hi (w : Ω) : ‖φ w - ψ w‖ ≤ 2 := by
    simpa only [h,g,one_add_one_eq_two] using norm_sub_le (φ w) (ψ w)
  have hb : Except μ 0 (fun _ => True) := Except.of_ae (ae_of_all _ fun _ => trivial)
  simpa using rare_integral (φ := fun w => φ w - ψ w) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 2) he hb hi (fun w _ => hi w) (fun _ h _ => sub_eq_zero.mpr h)

end Average

end
end KPZ.Jump
