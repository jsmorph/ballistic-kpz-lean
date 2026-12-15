module

public import KPZ.Response.Unfavorable.Theorem
public import KPZ.Response.Unfavorable.Interpolated

@[expose] public section

namespace KPZ.Response

open MeasureTheory Filter Set Calibration Fields Fields.Contact
open scoped NNReal
noncomputable section

variable {α K A H : ℝ}

theorem forcing_envelope (hα : 0 ≤ α) (hα' : α ≤ 1) (hK : 1 ≤ K)
    (hd : ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i))
    (hA : 0 < A) (hH : 0 < H) :
    ∃ D δ : ℝ, A < D ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ b : ℝ,
      δ ≤ (clocks t).real (favorable (A*realSpan α t) (H*realScale α t) (D*realSpan α t) b t) ∧
      δ ≤ (clocks t).real (unfavorable (A*realSpan α t) (H*realScale α t) b t) := by
  have hk := zero_lt_one.trans_le hK
  obtain ⟨D,δ,hD,hδ,h⟩ := lemma_19_7 (show 0 < A*(2*K) by positivity)
    (show 0 < H*(2*K) by positivity)
  have hD' : A < D := (le_mul_of_one_le_right hA.le (by linarith only [hK])).trans_lt hD
  have hD₀ := hA.trans hD'
  refine ⟨D*2,δ,by linarith,hδ,?_⟩
  filter_upwards [h,comparable_real hα hα' hK hd] with t ht hs b
  have ha : A*realSpan α t ≤ A*(2*K)*spatialWidth t := by
    rw [mul_assoc A]
    exact mul_le_mul_of_nonneg_left hs.2.2.2 hA.le
  have hh : H*realScale α t ≤ H*(2*K)*beta t := by
    rw [mul_assoc H]
    exact mul_le_mul_of_nonneg_left hs.2.1 hH.le
  have hd' : D*spatialWidth t ≤ D*2*realSpan α t := by
    rw [mul_assoc D]
    exact mul_le_mul_of_nonneg_left hs.2.2.1 hD₀.le
  refine ⟨(ht b).1.trans ?_,(ht b).2.trans (measureReal_mono (unfavorable_mono ha hh))⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t] with ω hc
  exact favorable_mono hc ha hh hd'

/-- Lemma 19.7 in the interpolated units of (cr-env). -/
theorem lemma_19_7_envelope :
    ∃ α : ℝ, 0 < α ∧ α < 1/2 ∧ ∀ A H : ℝ, 0 < A → 0 < H →
      ∃ D δ : ℝ, A < D ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ b : ℝ,
        δ ≤ (clocks t).real (favorable (A*realSpan α t) (H*realScale α t) (D*realSpan α t) b t) ∧
        δ ≤ (clocks t).real (unfavorable (A*realSpan α t) (H*realScale α t) b t) := by
  obtain ⟨α,K,hα,hα',hK,h⟩ := envelope_bound
  exact ⟨α,hα,hα',fun _ _ => forcing_envelope hα.le (by linarith) hK h⟩

end
end KPZ.Response
