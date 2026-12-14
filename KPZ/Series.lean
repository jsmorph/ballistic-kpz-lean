module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter
open scoped ENNReal
noncomputable section

theorem integral_le_series {ι : Type*} [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {g : ι → Ω → ℝ} {b : ι → ℝ}
    (hf : Integrable f μ) (hf' : ∀ ω, 0 ≤ f ω)
    (hg : ∀ j, Integrable (g j) μ) (hg' : ∀ j ω, 0 ≤ g j ω)
    (hb : Summable b) (hu : ∀ j, (∫ ω, g j ω ∂μ) ≤ b j)
    (h : ∀ᵐ ω ∂μ, ∃ j, f ω ≤ g j ω) : (∫ ω, f ω ∂μ) ≤ ∑' j, b j := by
  have hb' (j) := (integral_nonneg (hg' j)).trans (hu j)
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hb'),
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf'),
    ENNReal.ofReal_tsum_of_nonneg hb' hb]
  have hm (j) := (hg j).aemeasurable.ennreal_ofReal
  apply le_trans (b := ∫⁻ ω, ∑' j, ENNReal.ofReal (g j ω) ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [h] with ω hω
    obtain ⟨j,hj⟩ := hω
    exact (ENNReal.ofReal_le_ofReal hj).trans (le_tsum (fun k => ENNReal.ofReal (g k ω)) j)
  rw [lintegral_tsum hm]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal (hg j) (Eventually.of_forall (hg' j))]
  exact ENNReal.ofReal_le_ofReal (hu j)

theorem summable_exp_abs {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℤ => exp (-(a*|(j : ℝ)|))) := by
  have h := summable_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.mpr (by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [← exp_nat_mul,mul_comm] using h

end
end KPZ
