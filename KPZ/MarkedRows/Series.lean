module

public import KPZ.Series

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}

theorem series {F : ι → Ω → ℝ} {B : ι → ℝ}
    (hm : ∀ i, Measurable (F i)) (hn : ∀ i ω, 0 ≤ F i ω)
    (hi : ∀ i, Integrable (F i) μ) (he : ∀ i, (∫ ω, F i ω ∂μ) ≤ B i) (hs : Summable B) :
    Integrable (fun ω => ∑' i, F i ω) μ ∧
    (∫ ω, ∑' i, F i ω ∂μ) ≤ ∑' i, B i ∧
    ∀ᵐ ω ∂μ, Summable (fun i => F i ω) := by
  let G (ω : Ω) := ∑' i, ENNReal.ofReal (F i ω)
  have hg : Measurable G := Measurable.tsum fun i => (hm i).ennreal_ofReal
  have hB (i) := (integral_nonneg (hn i)).trans (he i)
  have h₁ : (∫⁻ ω, G ω ∂μ) ≤ ENNReal.ofReal (∑' i, B i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hB hs]
    unfold G
    rw [lintegral_tsum fun i => (hm i).ennreal_ofReal.aemeasurable]
    apply tsum_le_tsum
    intro i
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ (hn i))]
    exact ENNReal.ofReal_le_ofReal (he i)
  have h₂ := h₁.trans_lt ENNReal.ofReal_lt_top
  have h₃ : ∀ᵐ ω ∂μ, Summable (fun i => F i ω) := by
    filter_upwards [ae_lt_top hg h₂.ne] with ω h
    let f (i : ι) : ℝ≥0 := ⟨F i ω,hn i ω⟩
    apply (NNReal.summable_coe (f := f)).mpr
    apply ENNReal.tsum_coe_ne_top_iff_summable.mp
    simp only [ENNReal.coe_nnreal_eq]
    exact h.ne
  have heq : (∫⁻ ω, ENNReal.ofReal (∑' i, F i ω) ∂μ) = ∫⁻ ω, G ω ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [h₃] with ω hω using
      ENNReal.ofReal_tsum_of_nonneg (fun i => hn i ω) hω
  have hp : 0 ≤ᵐ[μ] (fun ω => ∑' i, F i ω) :=
    ae_of_all _ fun ω => tsum_nonneg fun i => hn i ω
  have h₄ : Integrable (fun ω => ∑' i, F i ω) μ :=
    ⟨(Measurable.tsum hm).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (heq.trans_lt h₂)⟩
  refine ⟨h₄,?_,h₃⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hB),
    ofReal_integral_eq_lintegral_ofReal h₄ hp,heq]
  exact h₁

end
end KPZ.MarkedRows
