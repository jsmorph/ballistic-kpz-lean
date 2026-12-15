module

public import KPZ.Reference.Convergence
public import KPZ.Calibration.LocalKernel

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {Q : FieldLaw} {τ : Time} {p : ℝ}
open Calibration (cellWeightTail cellWeightTail_summable cellWeightTail_nonneg)

def CompactSecond (Q : FieldLaw) :=
  ∀ K : Set R4up, IsCompact K → (∫⁻ f, supPower K 2 f ∂(Q : Measure Passage)) ≠ ∞

def budget (K : Set R4up) (F : Passage) : ℝ≥0∞ :=
  ∑' j : ℤ, ENNReal.ofReal (cellWeightTail j) * supPower K 2 (shiftField j 0 F)

theorem budget_finite (hQ : Laws.Invariants Q) (h₂ : CompactSecond Q) {K : Set R4up} (hk : IsCompact K) :
    ∀ᵐ F ∂(Q : Measure Passage), budget K F < ∞ := by
  have hm (j : ℤ) : Measurable (fun F =>
      ENNReal.ofReal (cellWeightTail j) * supPower K 2 (shiftField j 0 F)) :=
    measurable_const.mul ((supPower_measurable hk (by norm_num : (0:ℝ) < 2)).comp
      (hQ.translations j 0).measurable)
  apply ae_lt_top (Measurable.tsum hm)
  rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
  have he (j : ℤ) : (∫⁻ F, ENNReal.ofReal (cellWeightTail j) *
      supPower K 2 (shiftField j 0 F) ∂(Q : Measure Passage)) =
      ENNReal.ofReal (cellWeightTail j) * ∫⁻ F, supPower K 2 F ∂(Q : Measure Passage) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map
      (supPower_measurable hk (by norm_num)) (hQ.translations j 0).measurable,
      (hQ.translations j 0).map_eq]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top cellWeightTail_summable.tsum_ofReal_ne_top
    (h₂ K hk)

theorem translated (hQ : Laws.Invariants Q) (h₂ : CompactSecond Q) {K : Set R4up} (hk : IsCompact K) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ, ∀ q ∈ K,
      |shiftField j 0 F q| ≤ B * (1+|(j:ℝ)|) := by
  filter_upwards [budget_finite hQ h₂ hk] with F h
  refine ⟨√(budget K F).toReal,by positivity,fun j q hq => ?_⟩
  have hl : ENNReal.ofReal (cellWeightTail j) *
      ENNReal.ofReal (|shiftField j 0 F q|^(2:ℝ)) ≤ budget K F := by
    apply le_trans _ (le_tsum (fun j : ℤ =>
      ENNReal.ofReal (cellWeightTail j) * supPower K 2 (shiftField j 0 F)) j)
    exact mul_le_mul_right (le_iSup (fun x : K =>
      ENNReal.ofReal (|shiftField j 0 F x|^(2:ℝ))) ⟨q,hq⟩) _
  rw [← ENNReal.ofReal_mul (cellWeightTail_nonneg j),
    ENNReal.ofReal_le_iff_le_toReal h.ne,Real.rpow_two,Calibration.cellWeightTail,
    one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  exact hl

end
end KPZ.Reference
