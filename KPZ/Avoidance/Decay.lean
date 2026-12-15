module

public import KPZ.Avoidance.Inner

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields

variable {s q v : ℝ}

theorem decay (hs : 0 < s) (hs' : s ≤ 1) :
    ∀ᶠ t : ℝ in atTop, exp (-t) + gridFactor*t^4*rate (t^(s/4)) ≤
      2*exp (-(t^(s/80))/24) := by
  have ha : 0 < s/80 := by positivity
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((↑(4:ℕ):ℝ)/(s/80)) (1/24) (by norm_num)).comp (tendsto_rpow_atTop ha)).const_mul
      gridFactor
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with t ht ht'
  have hp := zero_lt_one.trans_le ht'
  change gridFactor*((t^(s/80))^((↑(4:ℕ):ℝ)/(s/80))*exp (-(1/24)*t^(s/80))) < 1 at ht
  rw [← rpow_mul hp.le,mul_div_cancel₀ _ ha.ne',rpow_natCast,← mul_assoc,
    show -(1/24)*t^(s/80) = -(t^(s/80))/24 by ring] at ht
  have hu : exp (-t) ≤ exp (-(t^(s/80))/24) := by
    apply exp_monotone
    have hh := rpow_le_rpow_of_exponent_le ht' (by linarith : s/80 ≤ 1)
    rw [rpow_one] at hh
    linarith
  rw [rate,← rpow_mul hp.le,show s/4*(1/20) = s/80 by ring,
    show -(t^(s/80))/12 = -(t^(s/80))/24 + -(t^(s/80))/24 by ring,exp_add]
  linarith only [hu,mul_le_mul_of_nonneg_right ht.le (exp_pos (-(t^(s/80))/24)).le]

theorem probability (hq : Cone q) (hs : 0 < s) (hs' : s ≤ 1) :
    ∀ᶠ T : ℝ≥0 in atTop, ∀ S : Set ℝ, S.Countable → Grid S T →
      Except process (2*exp (-((T:ℝ)^(s/80))/24)) (Bounds S T ((T:ℝ)^(s/2)) q) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hq.lt
  have hu : Cone v := ⟨hq.pos.trans hv,hv'⟩
  have ht := NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0))
  have hm := (tendsto_rpow_atTop (by positivity : (0:ℝ) < s/4)).comp ht
  filter_upwards [hm.eventually (transfer hq hu hv),hm.eventually (ready hv'),
    ht.eventually (decay hs hs'),eventually_ge_atTop 1,
    ht.eventually (smaller (A := 2) (C := 1) zero_lt_one (by linarith : s/4 < s/2))]
    with T h₁ h₂ h₃ hT h₄ S hS hg
  refine ((h₂ T hT S hS hg).mono h₃).imp ?_
  intro ρ hr
  have h : Bounds S T (2*(T:ℝ)^(s/4)) q ρ := h₁ hr
  simp only [one_mul,id_eq] at h₄
  exact ⟨h.grid,h.coherent,fun ha hd ht hx hr L hL hl p hp =>
    h.lower ha hd ht hx hr L (h₄.le.trans hL) hl p hp,
    fun ha hd ht hx hr hl hz => h.upper ha hd ht hx hr (h₄.le.trans hl) hz⟩

end
end KPZ.Avoidance
