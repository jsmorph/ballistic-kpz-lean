module

public import KPZ.ScaleContact.Ratio
public import KPZ.Response.Unfavorable.Theorem
public import KPZ.Response.Canonical

@[expose] public section

namespace KPZ.Fields.Contact

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response
open scoped KPZ.Response.Exposure

def returnEvent (t : ℝ≥0) (W H : ℝ) : Set Slice :=
  {ω | ∃ w, Segment ω 0 w ∧ inside (band 0 W) 0 w ∧ endpoint 0 w = 0 ∧
    speed*t - score w ≤ -H}

theorem measurable_return (t : ℝ≥0) (W H : ℝ) : MeasurableSet (returnEvent t W H) := by
  unfold returnEvent
  simp only [Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun w => (Segment.measurable _ w).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (MeasurableSet.const _)))

theorem return_at_scale (A : ℝ) :
    ∃ R δ : ℝ, 1 ≤ R ∧ 0 < δ ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ a W : ℝ,
      a ≤ A*beta t → spatialWidth t ≤ W →
      δ ≤ (clocks t).real (returnEvent t (R*W) a) := by
  obtain ⟨R,δ,hR,hδ,h⟩ := lemma_19_7 (A := 1) (H := max A 1) zero_lt_one
    (zero_lt_one.trans_le (le_max_right _ _))
  refine ⟨R,δ,hR.le,hδ,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht a W ha hw
  have h₀ := spatialWidth_pos ht
  have h₁ := zero_lt_one.trans hR
  have h₂ := h₀.trans_le hw
  apply (h 0).1.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [clocks_consistent t] with ω hc hf
  have hh : a ≤ max A 1*beta t :=
    ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (beta_pos _).le)
  have hg := favorable_mono hc (by positivity : 0 ≤ 1*spatialWidth t) hh
    (mul_le_mul_of_nonneg_left hw h₁.le) hf
  exact (favorable_iff hc (by positivity : 0 ≤ R*W)).mp hg 0 (by simp) 0 (by simp)

theorem dyadic_width (α : ℝ) (i : ℕ) :
    spatialWidth (2^i) ≤ realSpan α (2^i) := by
  have ht : 0 < ((2:ℝ≥0)^i:ℝ≥0) := by positivity
  have hb : beta (2^i) ≤ realScale α (2^i) := by
    rw [← show ((2^i:ℕ):ℝ≥0) = 2^i by simp,realScale_nat,scale_dyadic]
    simpa using beta_le_amplitude α i
  unfold spatialWidth angularWidth realSpan
  have ht' := NNReal.coe_pos.mpr ht
  have hp := beta_pos (2^i)
  exact mul_le_mul_of_nonneg_left (width_mono (by exact div_nonneg hp.le ht'.le)
    (by exact div_nonneg (realScale_pos _ _).le ht'.le)
    (div_le_div_of_nonneg_right hb ht'.le)) ht'.le

theorem proposition_18_5 {α : ℝ} (ha : 0 < α) (ha' : α < 1/2) :
    (∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t →
      realScale α t / realScale α s ≤ C*((t:ℝ)/s)^(1/2:ℝ)) ∧
    ∀ A : ℝ, ∃ R δ : ℝ, 1 ≤ R ∧ 0 < δ ∧ ∀ᶠ i : ℕ in atTop,
      realScale α (2^i) ≤ A*beta (2^i) →
      δ ≤ (clocks (2^i)).real (returnEvent (2^i) (R*realSpan α (2^i)) (realScale α (2^i))) := by
  refine ⟨realScale_ratio ha.le ha'.le,?_⟩
  intro A
  obtain ⟨R,δ,hR,hδ,h⟩ := return_at_scale A
  refine ⟨R,δ,hR,hδ,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0) < 2)).eventually h]
    with i hi hb
  exact hi _ _ hb (dyadic_width α i)

end
end KPZ.Fields.Contact
