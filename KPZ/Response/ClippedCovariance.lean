module

public import KPZ.Response.PriceMarginals

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X Y Z : Ω → ℝ} {U V W : Ω' → ℝ} {ε H : ℝ}

def squaredGap (Y Z : Ω → ℝ) := fun ω => (Y ω - Z ω)^2

def mixedCov (μ : Measure Ω) (X Y Z : Ω → ℝ) := covariance X (squaredGap Y Z) μ

private def gapMean (μ : Measure Ω) (H : ℝ) (Y Z : Ω → ℝ) :=
  ∫ ω, (residual H (Y ω) - residual H (Z ω))^2 ∂μ

private def gapProduct (μ : Measure Ω) (H : ℝ) (X Y Z : Ω → ℝ) :=
  ∫ ω, residual H (X ω) * (residual H (Y ω) - residual H (Z ω))^2 ∂μ

private theorem gapProduct_eq (hH : 0 ≤ H)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ) :
    gapProduct μ H X Y Z =
      (∫ ω, residual H (X ω) * residual H (Y ω) * residual H (Y ω) ∂μ) +
      (∫ ω, residual H (X ω) * residual H (Z ω) * residual H (Z ω) ∂μ) -
      2 * (∫ ω, residual H (X ω) * residual H (Y ω) * residual H (Z ω) ∂μ) := by
  have h₁ := residual_triple_integrable hH hX hY hY
  have h₂ := residual_triple_integrable hH hX hZ hZ
  have h₃ := residual_triple_integrable hH hX hY hZ
  rw [← integral_add h₁ h₂,← integral_const_mul,← integral_sub _ (h₃.const_mul 2)]
  · apply integral_congr_ae
    exact Eventually.of_forall fun ω => by ring
  · exact h₁.add h₂

private theorem gapProduct_error (h : PricesClose μ X Y Z ν U V W ε) (hH : 0 ≤ H) :
    |gapProduct μ H X Y Z - gapProduct ν H U V W| ≤ 96 * H^2 * ε := by
  rw [gapProduct_eq hH h.left.1 h.left.2.1 h.left.2.2,
    gapProduct_eq hH h.right.1 h.right.2.1 h.right.2.2]
  have h₁ := abs_le.mp (h.repeat_last.residual_triple hH)
  have h₂ := abs_le.mp (h.swap_last.repeat_last.residual_triple hH)
  have h₃ := abs_le.mp (h.residual_triple hH)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem gapMean_error (h : PricesClose μ X Y Z ν U V W ε) (hH : 0 < H) :
    |gapMean μ H Y Z - gapMean ν H V W| ≤ 96 * H * ε := by
  have he := gapProduct_error h.rotate.erase.rotate.rotate hH.le
  simp only [gapProduct,Pi.zero_apply,residual_zero hH.le,integral_const_mul,
    ← mul_sub,abs_mul,abs_of_pos hH] at he
  apply le_of_mul_le_mul_left _ hH
  exact he.trans_eq (by ring)

private theorem residual_memLp (hH : 0 ≤ H) (hX : Integrable X μ) :
    MemLp (fun ω => residual H (X ω)) 2 μ := by
  apply MemLp.of_bound (residual_aemeasurable hX H).aestronglyMeasurable (2*H)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (residual_bounds hH _).1]
  exact (residual_bounds hH _).2

private theorem gap_bound (hH : 0 ≤ H) (x y : ℝ) : (residual H x - residual H y)^2 ≤ 4*H^2 := by
  have hh : |residual H x - residual H y| ≤ 2*H :=
    abs_le.mpr ⟨by linarith [residual_bounds hH x,residual_bounds hH y],
      by linarith [residual_bounds hH x,residual_bounds hH y]⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h
  linarith

private theorem residualGap_memLp (hH : 0 ≤ H) (hY : Integrable Y μ) (hZ : Integrable Z μ) :
    MemLp (fun ω => (residual H (Y ω) - residual H (Z ω))^2) 2 μ := by
  have hm : AEMeasurable (fun ω => residual H (Y ω) - residual H (Z ω)) μ :=
    (residual_aemeasurable hY H).sub (residual_aemeasurable hZ H)
  apply MemLp.of_bound (hm.pow_const 2).aestronglyMeasurable (4*H^2)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact gap_bound hH _ _

private theorem clipped_cov_eq (hH : 0 ≤ H)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ) :
    mixedCov μ (clipped H ∘ X) (clipped H ∘ Y) (clipped H ∘ Z) =
      (∫ ω, residual H (X ω) ∂μ) * gapMean μ H Y Z - gapProduct μ H X Y Z := by
  have hx := residual_memLp hH hX
  have hy := residualGap_memLp hH hY hZ
  have he : squaredGap (clipped H ∘ Y) (clipped H ∘ Z) =
      fun ω => (residual H (Y ω) - residual H (Z ω))^2 := by
    funext ω
    simp only [squaredGap,Function.comp_apply,residual]
    ring
  have he' : clipped H ∘ X = fun ω => H - residual H (X ω) := by
    funext ω
    simp [residual]
  rw [mixedCov,he,he',covariance_const_sub_left (hx.integrable (by norm_num)),
    covariance_eq_sub hx hy,neg_sub]
  rfl

private theorem residual_mean_bound (hH : 0 ≤ H) (X : Ω → ℝ) :
    |∫ ω, residual H (X ω) ∂μ| ≤ 2*H := by
  rw [← Real.norm_eq_abs,← mul_one (2*H),← probReal_univ (μ := μ)]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (residual_bounds hH _).1]
  exact (residual_bounds hH _).2

private theorem gapMean_bound (hH : 0 ≤ H) (Y Z : Ω → ℝ) : |gapMean μ H Y Z| ≤ 4*H^2 := by
  rw [gapMean,← Real.norm_eq_abs,← mul_one (4*H^2),← probReal_univ (μ := μ)]
  apply norm_integral_le_of_norm_le_const
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact gap_bound hH _ _

theorem PricesClose.clipped_covariance (h : PricesClose μ X Y Z ν U V W ε) (hH : 0 < H) :
    |mixedCov μ (clipped H ∘ X) (clipped H ∘ Y) (clipped H ∘ Z) -
      mixedCov ν (clipped H ∘ U) (clipped H ∘ V) (clipped H ∘ W)| ≤ 384 * H^2 * ε := by
  rw [clipped_cov_eq hH.le h.left.1 h.left.2.1 h.left.2.2,
    clipped_cov_eq hH.le h.right.1 h.right.2.1 h.right.2.2]
  have h₁ := mul_le_mul (h.residual_one hH) (gapMean_bound (μ := μ) hH.le Y Z)
    (abs_nonneg _) ((abs_nonneg _).trans (h.residual_one hH))
  have h₂ := mul_le_mul (residual_mean_bound (μ := ν) hH.le U) (gapMean_error h hH)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₁ h₂
  have h₃ := abs_le.mp (gapProduct_error h hH.le)
  exact abs_le.mpr ⟨by linarith [abs_le.mp h₁,abs_le.mp h₂],by linarith [abs_le.mp h₁,abs_le.mp h₂]⟩

end Response

end
end KPZ
