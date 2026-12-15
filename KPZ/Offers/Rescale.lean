module

public import KPZ.Offers.Separate
public import KPZ.Gain.Theorem

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {κ θ ζ ρ δ b C₀ : ℝ}

section

variable {M : ℝ≥0}

theorem smaller_slack (hk : 0 < κ) (hk' : κ < 1) :
    ∀ᶠ M : ℝ≥0 in atTop, (M:ℝ)^(-κ/2)*beta M ≤ beta (M^(1-κ)) := by
  obtain ⟨C,η,_,hη,h⟩ := beta_upper_growth
  filter_upwards [eventually_ge_atTop 1,(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
    (absorbs (show κ*(1/2-η) < κ/2 by linarith [mul_pos hk hη]) C)]
    with M hM hv
  have hM₁ : 1 ≤ (M:ℝ) := hM
  have hM₀ := zero_lt_one.trans_le hM₁
  have hs : 1 ≤ M^(1-κ) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow,NNReal.coe_one]
    exact one_le_rpow hM₁ (by linarith)
  have ht : M^(1-κ) ≤ M := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow]
    exact (rpow_le_rpow_of_exponent_le hM₁ (by linarith : 1-κ ≤ 1)).trans_eq (rpow_one _)
  have h₁ := h _ _ hs ht
  rw [NNReal.coe_rpow,rpow_sub hM₀,rpow_one,div_div_cancel₀ hM₀.ne',
    ← rpow_mul hM₀.le] at h₁
  rw [neg_div,rpow_neg hM₀.le,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (beta_pos _)).mp (h₁.trans hv)

theorem offer_exponent (hk : 0 < κ) (C₀ : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ M : ℝ≥0 in atTop,
    ∀ U : ℝ, (M:ℝ)^κ ≤ U → 2*(M:ℝ)^C₀ ≤ U^b := by
  let b := (max C₀ 0 + 1)/κ
  have hb : 0 < b := by unfold b; positivity
  have hC : C₀ < κ*b := by
    unfold b
    rw [mul_div_cancel₀ _ hk.ne']
    exact lt_add_of_le_of_pos (le_max_left _ _) one_pos
  refine ⟨b,hb,?_⟩
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually (absorbs hC 2)]
    with M hh U hU
  simp only [id_eq] at hh
  apply hh.trans
  rw [rpow_mul M.coe_nonneg]
  exact rpow_le_rpow (by positivity) hU hb.le

theorem ratio_scale (hk' : κ < 1) (hM : 1 ≤ M) (hn : M ≤ N) :
    1 ≤ M^(1-κ) ∧ (M:ℝ)^κ ≤ (N:ℝ)/↑(M^(1-κ)) ∧
    (N:ℝ) = ((N:ℝ)/↑(M^(1-κ)))*↑(M^(1-κ)) := by
  have hM₁ : 1 ≤ (M:ℝ) := hM
  have hM₀ := zero_lt_one.trans_le hM₁
  have hs : 1 ≤ M^(1-κ) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_rpow,NNReal.coe_one]
    exact one_le_rpow hM₁ (sub_nonneg.mpr hk'.le)
  have hs₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  refine ⟨hs,?_,(div_mul_cancel₀ _ hs₀.ne').symm⟩
  apply le_trans _ (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hn) hs₀.le)
  rw [NNReal.coe_rpow,rpow_sub hM₀,rpow_one,div_div_cancel₀ hM₀.ne']

theorem ratio_ceiling {U : ℝ} (hM : 1 ≤ M) (hU : (M:ℝ)^κ ≤ U)
    (hr : (N:ℝ) = U*↑(M^(1-κ))) (hn : N ≤ M^(1+ζ)) (hρ : 0 < ρ)
    (ht : θ+ζ ≤ κ*ρ) :
    U^(1-ρ)*↑(M^(1-κ)) ≤ (↑(M^(1-θ)):ℝ) := by
  have hM₁ : 1 ≤ (M:ℝ) := hM
  have hM₀ := zero_lt_one.trans_le hM₁
  have hU₀ := (rpow_pos_of_pos hM₀ κ).trans_le hU
  rw [rpow_sub hU₀,rpow_one,div_mul_eq_mul_div,← hr,div_le_iff₀ (by positivity),
    NNReal.coe_rpow]
  apply le_trans (NNReal.coe_le_coe.mpr hn)
  rw [NNReal.coe_rpow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hU hρ.le) (by positivity))
  rw [← rpow_mul hM₀.le,← rpow_add hM₀]
  exact rpow_le_rpow_of_exponent_le hM₁ (by linarith)

theorem ratio_probability {U : ℝ} (hM : 1 ≤ M) (hU : (M:ℝ)^κ ≤ U)
    (hd : 0 < δ) : U^(-δ) ≤ (M:ℝ)^(-(κ*δ)) := by
  rw [← mul_neg,rpow_mul M.coe_nonneg]
  exact rpow_le_rpow_of_nonpos (rpow_pos_of_pos (zero_lt_one.trans_le hM) κ) hU
    (neg_nonpos.mpr hd.le)

end

end
end KPZ.Offers
