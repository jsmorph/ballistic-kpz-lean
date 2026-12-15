module

public import KPZ.EnvelopeMarks.Estimates

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact Comparison.Endpoint

variable {α b C H K : ℝ}

theorem marks (h : Rates α ξ) (hb : b < 1)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hp : 1 ≤ p) (hH : 1 ≤ H)
    (hw : ∀ t : ℝ≥0, 1 ≤ t → ∀ u : ℝ, 1 ≤ u → ∀ z : ℤ,
      Except (clocks t) (H*exp (-u)) (Witness α ξ b t C K p u z))
    (hp' : p ≤ q) : Marks α ξ b q := by
  let D := max K (H*exp 1)
  have hD : K ≤ D := le_max_left _ _
  have hC' := zero_lt_one.trans_le hC
  refine ⟨D,C⁻¹,hK.trans hD,by positivity,?_⟩
  intro t ht z
  obtain ⟨Y,hY,h₁,hy,hg⟩ := select h hb ht hC hK hp hH (hw t ht)
  let f := relabel (Equiv.addRight z)
  have hf : MeasurePreserving f (clocks t) (clocks t) := relabel_clocks _ _
  refine ⟨Y ∘ f,hY.comp hf.measurable,fun ω => h₁ (f ω),?_,?_⟩
  · intro v
    have hm : MeasurableSet {ω | v < Y ω} := measurableSet_lt measurable_const hY
    have he := hy v
    rw [←hf.measureReal_preimage hm.nullMeasurableSet] at he
    rw [neg_mul,inv_mul_eq_div]
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  intro ω x y hx hy'
  have hx' : |((x-z:ℤ):ℝ)| ≤ radius α t := by rwa [Int.cast_sub]
  have hd : |((y-z:ℤ):ℝ)-(x-z:ℤ)| ≤ b*t := by
    rw [Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right];exact hy'
  obtain ⟨hl,hu⟩ := hg (f ω) (x-z) (y-z) hx' hd
  unfold f at hl hu
  simp only [Q0_shift,sub_add_cancel,sub_sub_sub_cancel_right] at hl hu
  change B t (y-x)/C-C*(Y (f ω)/C)*realScale α t ≤ Q0 t x y ω at hl
  rw [mul_div_cancel₀ _ hC'.ne',div_eq_inv_mul,mul_comm (Y (f ω))] at hl
  refine ⟨hl,?_⟩
  let w := Y (f ω)
  let a := charge α t (y-x)
  have ha : 0 ≤ a := charge_nonneg _ _ _
  have hw : 1 ≤ w := h₁ _
  have hw₀ := zero_lt_one.trans_le hw
  have hw' : w/C ≤ w := div_le_self hw₀.le hC
  have hv : (w/C+a)^p ≤ (w+a)^q :=
    (rpow_le_rpow (by positivity) (add_le_add_left hw' _) (zero_le_one.trans hp)).trans
      (rpow_le_rpow_of_exponent_le (le_add_of_le_of_nonneg hw ha) hp')
  apply hu.trans
  have hc := (realScale_pos α t).le.trans (le_weight h.pos.le α t (y-x))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hD hv (by positivity)
    (zero_le_one.trans (hK.trans hD))) hc)
  change D * (w+a)^q * weight α ξ t (y-x) ≤
    D * realScale α t * relative α t (y-x)^ξ * (w+a)^q
  exact le_of_eq (by unfold weight;ring)

/-- Lemma 18.9 for all real durations at least one and every interior cone.
The proof uses the fixed-unit limit of β. -/
theorem lemma_18_9 (hα : 0 < α) (hα' : α < 1/2)
    (hξ : (1/2-α)/(1-α) < ξ) (hξ' : ξ < 1/2) (hb : b < 1) :
    Mean α ∧ ∀ᶠ q : ℝ in atTop, Moments α ξ b q ∧ Marks α ξ b q := by
  have h : Rates α ξ := ⟨hα,hα',hξ,hξ'⟩
  obtain ⟨C,K,p,H,hC,hK,hp,hH,hw⟩ := h.uniform hb
  refine ⟨h.mean,?_⟩
  filter_upwards [eventually_ge_atTop p] with q hq
  exact ⟨moments h hK hp hH hw hq, marks h hb hC hK hp hH hw hq⟩

end
end KPZ.EnvelopeMarks
