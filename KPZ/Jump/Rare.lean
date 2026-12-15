module

public import KPZ.Jump.Products
public import KPZ.Response.WeightNorm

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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {φ ψ : Ω → ℝ} {P : Ω → Prop}

theorem rare (hφ : NormBound μ φ 2 B) (hψ : NormBound μ ψ 2 C)
    (hδ : 0 ≤ δ) (h : Except μ (δ^2) P) (he : ∀ w, P w → φ w = ψ w) :
    |(∫ x, φ x ∂μ) - ∫ x, ψ x ∂μ| ≤ (B+C)*δ := by
  let S := toMeasurable μ {w | ¬P w}
  have hs : μ.real S ≤ δ^2 := by
    unfold S
    rw [measureReal_def,measure_toMeasurable]
    exact h
  have hi := Response.Truncation.indicator_norm (measurableSet_toMeasurable _ _) hδ hs
  have hb := (hφ.sub hψ (by norm_num)).mul (r := 1) hi
  have hr : (φ - ψ) * (S.indicator fun _ => (1:ℝ)) = φ - ψ := by
    funext w
    by_cases hw : w ∈ S
    · simp [hw]
    have hh : P w := by_contra fun hn => hw (subset_toMeasurable _ _ hn)
    simp [he w hh]
  rw [hr] at hb
  rw [← integral_sub (hφ.finite.integrable (by norm_num)) (hψ.finite.integrable (by norm_num))]
  exact hb.mean le_rfl

omit [IsProbabilityMeasure μ] in
theorem norm_of_square (hφ : Measurable φ) (hc : 0 ≤ C)
    (h₁ : Integrable (fun x => φ x^2) μ) (h₂ : (∫ x, φ x^2 ∂μ) ≤ C^2) :
    NormBound μ φ 2 C := by
  refine ⟨(memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mpr h₁,?_⟩
  apply le_of_sq_le_sq _ hc
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hφ.aestronglyMeasurable]
  norm_num [Real.norm_eq_abs]
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact h₂

omit [IsProbabilityMeasure μ] in
theorem norm_weight (hφ : NormBound μ φ 2 B) (hψ : Test C ψ) (hc : 0 ≤ C) :
    NormBound μ (fun x => φ x*ψ x) 2 (C*B) := by
  apply (hφ.const_mul hc).mono_ae (hφ.finite.aestronglyMeasurable.mul
    hψ.measurable.aestronglyMeasurable)
  filter_upwards with w
  rw [Pi.mul_apply,abs_mul,abs_mul,abs_of_nonneg hc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hψ.bound _) (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem exp_error (hC : 1 ≤ C) (h : Except μ (C*exp (-u)) P) :
    Except μ ((C*exp (-u/2))^2) P := by
  apply h.mono
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  rw [show 2*(-u/2) = -u by ring]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by decide)) (exp_pos _).le

theorem normalized_norms (h : CurrentBound σ ν) (A T : ℝ≥0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : Time, τ.val ≤ T → ∀ y : ℝ,
      ∀ g : Line, LipschitzWith A g →
        NormBound (σ.prod ν : Measure Pair) (gain τ g y) q (C*canonicalHeight τ) := by
  obtain ⟨C,p,hC,hp,h₁⟩ := h A T
  obtain ⟨K,hK,h₂⟩ := Fields.norms_of_exponential (μ := (σ.prod ν : Measure Pair))
    hq hq' (zero_lt_one.trans_le hC) p
  refine ⟨max 1 K,le_max_left _ _,fun τ ht y g hg => ?_⟩
  have ha := canonicalHeight_pos τ
  apply NormBound.mono _ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)
  apply h₂ ha (measurable_gain _ _ _)
  intro u hu
  apply le_trans _ (h₁ τ ht y u hu)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw he
  change C*canonicalHeight τ*u^p < |gain τ g y w| at hw
  rw [mul_right_comm C] at hw
  exact hw.not_ge (he g hg y (by simpa using (canonicalWidth_pos τ).le)).change

end
end KPZ.Jump
