module

public import KPZ.Flat.Average
public import KPZ.Jump.Rare

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw}

def short (n : ℕ) : Time := ⟨((1/2 : ℝ)^n)^3,by change 0 < ((1/2 : ℝ)^n)^3; positivity⟩

theorem short_height (n : ℕ) : canonicalHeight (short n) = (1/2 : ℝ)^n := by
  convert Real.pow_rpow_inv_natCast (x := (1/2:ℝ)^n) (by positivity)
    (by decide : 3 ≠ 0) using 1
  norm_num [canonicalHeight,short]

theorem short_limit : Tendsto (fun n => (short n).val) atTop (𝓝 0) := by
  simpa [short] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).pow 3

theorem initial (h : Normalized σ P) (y : ℝ) :
    ∀ᵐ w ∂(σ.prod P : Measure Pair),
      Tendsto (fun n => Profiles.evolve (short n) w y) atTop (𝓝 (w.1 y)) := by
  obtain ⟨C,hC,hu⟩ := Jump.normalized_norms h.bounds 0 1 (q := 1) le_rfl (by simp)
  let F (n : ℕ) := gain (short n) 0 y
  have hm (n : ℕ) : Measurable (F n) := measurable_gain _ _ _
  have he (n : ℕ) : (∫⁻ w, ‖F n w‖ₑ ∂(σ.prod P : Measure Pair)) ≤
      ENNReal.ofReal (C*(1/2:ℝ)^n) := by
    have h₁ : (short n).val ≤ (1 : ℝ≥0) := by
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hb := hu _ h₁ y 0 (LipschitzWith.const 0)
    rw [short_height] at hb
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hb.finite.integrable le_rfl)]
    exact ENNReal.ofReal_le_ofReal (hb.mean_abs le_rfl)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left C
  have ht : (∫⁻ w, ∑' n, ‖F n w‖ₑ ∂(σ.prod P : Measure Pair)) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hm n).eNorm.aemeasurable)]
    exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum he)
  filter_upwards [ae_lt_top' (by fun_prop) ht] with w hw
  have hl := (ENNReal.summable_toReal hw.ne).tendsto_atTop_zero
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [F,gain,addDrift] using hl

end
end KPZ.Flat
