module

public import KPZ.Response.AnnulusEvents
public import KPZ.Response.TimedMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal

section
variable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α}

theorem product_bound {f g : Ω → ℝ≥0∞} {u v : ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hu : (∫⁻ ω, f ω ^ 2 ∂μ) ≤ u ^ 2)
    (hv : (∫⁻ ω, g ω ^ 2 ∂μ) ≤ v ^ 2) :
    (∫⁻ ω, f ω * g ω ∂μ) ≤ u * v := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  refine h.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hu (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hv (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq ?_)
  rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul]
  norm_num

variable [SFinite μ] [SFinite ν]

private theorem swap_mul {f : Ω → α → ℝ≥0∞} {g : Ω → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g) :
    (∫⁻ ω, (∫⁻ a, f ω a ∂ν) * g ω ∂μ) = ∫⁻ a, ∫⁻ ω, f ω a * g ω ∂μ ∂ν := by
  simp_rw [← lintegral_mul_const _ hf.of_uncurry_left]
  apply lintegral_lintegral_swap
  exact (hf.mul (hg.comp measurable_fst)).aemeasurable

theorem square_minkowski {f : Ω → α → ℝ≥0∞} {g : α → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g)
    (h : ∀ᵐ a ∂ν, (∫⁻ ω, f ω a ^ 2 ∂μ) ≤ g a ^ 2) :
    (∫⁻ ω, (∫⁻ a, f ω a ∂ν) ^ 2 ∂μ) ≤ (∫⁻ a, g a ∂ν) ^ 2 := by
  simp_rw [pow_two]
  rw [swap_mul hf hf.lintegral_prod_right, ← lintegral_mul_const _ hg]
  refine lintegral_mono_ae (h.mono fun a ha => ?_)
  simp_rw [mul_comm (f _ a)]
  rw [swap_mul hf hf.of_uncurry_right, mul_comm, ← lintegral_mul_const _ hg]
  exact lintegral_mono_ae (h.mono fun b hb =>
    product_bound hf.of_uncurry_right hf.of_uncurry_right hb ha)

end

theorem square_rare {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} {W : Ω → ℝ} {B δ : ℝ}
    (hf : Measurable f) (hw : ∀ᵐ ω ∂μ, f ω ≤ ENNReal.ofReal (W ω))
    (hW : NormBound μ W 4 B) (hn : ∀ ω, 0 ≤ W ω)
    (hδ : 0 ≤ δ) (he : μ.real {ω | f ω ≠ 0} ≤ (δ^2)^2) :
    (∫⁻ ω, f ω ^ 2 ∂μ) ≤ ENNReal.ofReal (B*δ) ^ 2 := by
  have hB := hW.sq
  have hi : (∫⁻ ω, ENNReal.ofReal ((f ω).toReal ^ 2) ∂μ) ≤
      ENNReal.ofReal (B^2*δ^2) := by
    refine Truncation.restricted_lintegral (measurableSet_eq_fun hf measurable_const).compl
      (sq_nonneg _) he hB (fun ω => sq_nonneg (W ω)) ?_
    filter_upwards [hw] with ω hω
    have h := ENNReal.toReal_le_of_le_ofReal (hn ω) hω
    refine ⟨?_,fun he' => ?_⟩
    · rw [Pi.pow_apply]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg h _
    · simp [not_not.mp (show ¬f ω ≠ 0 from he')]
  rw [← ENNReal.ofReal_pow (mul_nonneg hW.nonneg hδ),mul_pow]
  refine (lintegral_congr_ae ?_).trans_le hi
  filter_upwards [hw] with ω hω
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (ne_of_lt (hω.trans_lt ENNReal.ofReal_lt_top))]

end Annulus

end Coordinates

end Response

end
end KPZ
