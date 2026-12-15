module

public import KPZ.Calibration.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

/-- The upper bound in (cr-beta). -/
def BetaUpperGrowth : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t →
    beta t / beta s ≤ C * ((t : ℝ) / s) ^ (1/2 - ε)

private theorem pressure_scale {K t : ℝ≥0} {q : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hq : 0 ≤ q) (h : q * beta (K*t) ≤ beta t) :
    normalizedPressure q t ≤ 1 / (K:ℝ) := by
  have hz : q / beta t ≤ 1 / beta (K*t) := by
    rw [div_le_div_iff₀ (beta_pos _) (beta_pos _),one_mul]
    exact h
  have hu := normalizedPressure_le (mul_pos hK ht)
  unfold normalizedPressure at hu ⊢
  apply le_trans (mul_le_mul_of_nonneg_left
    (pressure_mono (div_nonneg hq (beta_pos _).le) (one_div_pos.mpr (beta_pos _)).le hz)
    t.coe_nonneg)
  rwa [NNReal.coe_mul,mul_assoc,← le_div_iff₀' (NNReal.coe_pos.mpr hK)] at hu

private theorem pick_scale {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∃ q : ℝ, 0 < q ∧ 2*q * (C * (K:ℝ)^(1/2-ε)) = 1 ∧
      2 * (1/(K:ℝ)) ≤ δ * q^2 := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < 2*ε)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  obtain ⟨K,hK,hK'⟩ := ((eventually_ge_atTop (1:ℝ≥0)).and
    (ht.eventually_ge_atTop (8*C^2/δ))).exists
  have hk := NNReal.coe_pos.mpr (zero_lt_one.trans_le hK)
  let q := 1/(2*C*(K:ℝ)^(1/2-ε))
  refine ⟨K,hK,q,by unfold q; positivity,by unfold q; field_simp,?_⟩
  change 8*C^2/δ ≤ (K:ℝ)^(2*ε) at hK'
  rw [div_le_iff₀ hδ] at hK'
  have hh : ((K:ℝ)^(1/2-ε))^2 * (K:ℝ)^(2*ε) = K := by
    rw [← rpow_mul_natCast hk.le,← rpow_add hk]
    norm_num
    rw [show (1/2-ε)*2+2*ε = 1 by ring,rpow_one]
  have hl := mul_le_mul_of_nonneg_left hK' (sq_nonneg ((K:ℝ)^(1/2-ε)))
  rw [← mul_assoc _ _ δ,hh] at hl
  unfold q
  field_simp
  rw [show (1-2*ε)/2 = 1/2-ε by ring]
  linarith only [hl]

theorem BetaUpperGrowth.small_tilt (h : BetaUpperGrowth) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ ∀ t : ℝ≥0, 1 ≤ t →
      centeredMGF (2*q / beta t) t ≤ 1 + δ*q^2 := by
  obtain ⟨C,ε,hC,hε,h⟩ := h
  obtain ⟨K,hK,q,hq,he,hd⟩ := pick_scale hC hε hδ
  have hk := zero_lt_one.trans_le hK
  have hk' := NNReal.coe_pos.mpr hk
  refine ⟨q,hq,fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  have hb := h t (K*t) ht (le_mul_of_one_le_left ht'.le hK)
  rw [NNReal.coe_mul,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr ht').ne'] at hb
  have hs : 2*q * beta (K*t) ≤ beta t := by
    have ha := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*q)).trans_eq he
    rwa [← mul_div_assoc,div_le_iff₀ (beta_pos _),one_mul] at ha
  have hp := pressure_scale hk ht' (by positivity) hs
  rw [normalizedPressure,mul_comm] at hp
  refine (centeredMGF_le (div_nonneg (by positivity) (beta_pos _).le) ht').trans
    ((exp_monotone hp).trans ?_)
  have hx : |1/(K:ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_iff₀ hk',one_mul]
    exact_mod_cast hK
  have hl := abs_exp_sub_one_le hx
  rw [abs_of_pos (by positivity : 0 < 1/(K:ℝ))] at hl
  linarith only [(abs_le.mp hl).2,hd]

end Response

end
end KPZ
