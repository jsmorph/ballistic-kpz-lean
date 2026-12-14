module

public import KPZ.Response.EarlyCut
public import KPZ.Response.ScalarExchange

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Intervals Fields

variable {ζ a C p δ : ℝ}

private theorem extra_budget (hg : BetaGrowth) (hζ : 0 < ζ)
    (hp : 0 < p) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ δ ∧ ∀ᶠ n : ℝ≥0 in atTop,
      C*beta n*((n:ℝ)^b)^p ≤ beta ((n^(1+ζ))^(1-ζ/(2+2*ζ))) := by
  obtain ⟨c,η,hc,hη,h⟩ := hg
  let r := ζ/2*η
  have hr : 0 < r := by unfold r; positivity
  let b := min δ (r/(2*p))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b*p ≤ r/2 := by
    have h₀ : b ≤ r/(2*p) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*p)).mp h₀]
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h₁ := (tendsto_rpow_atTop (by linarith : 0 < r-b*p)).comp ht
  refine ⟨b,hb,min_le_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop 1,h₁.eventually_ge_atTop (C/c)] with n hn h₂
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have h₃ : (1+ζ)*(1-ζ/(2+2*ζ)) = 1+ζ/2 := by field_simp; ring
  rw [← NNReal.rpow_mul,h₃]
  have h₄ : n ≤ n^(1+ζ/2) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow]
    simpa using rpow_le_rpow_of_exponent_le hn₁ (show 1 ≤ 1+ζ/2 by linarith)
  have h₅ := h n _ hn h₄
  rw [NNReal.coe_rpow,rpow_add hn₀,rpow_one,mul_div_cancel_left₀ _ hn₀.ne',
    ← rpow_mul hn₀.le] at h₅
  change C/c ≤ (n:ℝ)^(r-b*p) at h₂
  rw [rpow_sub hn₀,div_le_div_iff₀ hc (by positivity)] at h₂
  rw [mul_right_comm,← rpow_mul hn₀.le]
  exact (le_div_iff₀ (beta_pos n)).mp (h₂.trans (by rw [mul_comm]; exact h₅))

private theorem rare_motion (ha : 0 < a) (c d C : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, C*(n:ℝ)^c*exp (-(n:ℝ)^a) ≤ (n:ℝ)^(-d) := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((c+d)/a) 1 (by norm_num)).comp
    (tendsto_rpow_atTop ha)).comp ht).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hn₀
  have hp := NNReal.coe_pos.mpr hn₀
  change C*(((n:ℝ)^a)^((c+d)/a)*exp (-1*(n:ℝ)^a)) < 1 at hn
  rw [neg_one_mul,← rpow_mul hp.le,mul_div_cancel₀ _ ha.ne',rpow_add hp] at hn
  rw [rpow_neg hp.le,← one_div,le_div_iff₀ (by positivity)]
  linarith only [hn]

theorem SingletonMeeting.common (hm : SingletonMeeting (ζ/(2+2*ζ))) (hζ : 0 < ζ)
    (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) : CommonEndpoints ζ := by
  obtain ⟨D,d,hD,hd,hm⟩ := hm
  obtain ⟨K,_,C,p,δ,_,hp,hδ,he⟩ := early_cut ha hc hg hs
  obtain ⟨b,hb,hb',h₀⟩ := extra_budget (C := C) hg hζ hp hδ
  obtain ⟨T,hT⟩ := eventually_atTop.mp hm
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hz := (tendsto_rpow_atTop hζ).comp ht
  refine ⟨b,d,D+1,hb,hd,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T,h₀,he,
    hz.eventually_ge_atTop (3*K:ℝ),rare_motion hb (1+ζ) d C]
    with n hn hn' h₀ he hz hr
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let N := n^(1+ζ)
  have hN : n ≤ N := by
    unfold N
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow]
    simpa using rpow_le_rpow_of_exponent_le hn₁ (show 1 ≤ 1+ζ by linarith)
  obtain ⟨t,ht,ht',ht''⟩ := he _ (one_le_rpow hn₁ hb.le)
    (rpow_le_rpow_of_exponent_le hn₁ hb') N hN
  have h₁ : (t:ℝ) ≤ (N:ℝ)/3 := by
    have ht' := NNReal.coe_le_coe.mpr ht'
    rw [NNReal.coe_mul] at ht'
    unfold N
    rw [NNReal.coe_rpow,rpow_add hn₀,rpow_one]
    change 3*(K:ℝ) ≤ (n:ℝ)^ζ at hz
    linarith only [ht',mul_le_mul_of_nonneg_left hz hn₀.le]
  have h₂ := hT _ (hn'.trans hN) _ (zero_lt_one.trans_le (hn.trans ht)) h₁
  apply (ht'' _ h₀).trans
  rw [add_mul,one_mul]
  apply add_le_add (h₂.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hn₀ (NNReal.coe_le_coe.mpr hN) (neg_nonpos.mpr hd.le)) hD.le))
  unfold N
  rw [NNReal.coe_rpow]
  exact hr

end Response

end
end KPZ
