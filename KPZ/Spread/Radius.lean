module

public import KPZ.Spread.Confinement
public import KPZ.Spread.Atom
public import KPZ.Fields.ShapePower

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {t : ℝ≥0} {c B κ C : ℝ}

def radius (κ : ℝ) (t : ℝ≥0) := ⌈2*t * (t:ℝ)^(-κ)⌉₊

theorem radius_lower (κ : ℝ) (ht : 0 < (t:ℝ)) :
    (t:ℝ)^(-κ) ≤ (radius κ t:ℝ)/(2*t) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact Nat.le_ceil _

theorem radius_small (hk : 0 < κ) :
    ∀ᶠ t : ℝ≥0 in atTop, (radius κ t:ℝ)/(2*t) ≤ 1 := by
  have h := (tendsto_rpow_atTop hk).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h.eventually_ge_atTop 2,eventually_ge_atTop 1] with t hh ht
  have ht' : (1:ℝ) ≤ t := ht
  have hp := zero_lt_one.trans_le ht'
  have he : 2 ≤ (t:ℝ)^κ := hh
  have h₁ : (t:ℝ)^(-κ) ≤ 1/2 := by
    rw [rpow_neg hp.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  rw [div_le_one (by positivity)]
  apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2*t*(t:ℝ)^(-κ))).le.trans
  linarith [mul_le_mul_of_nonneg_left h₁ hp.le]

theorem radius_card (hk : κ ≤ 1) (ht : 1 ≤ (t:ℝ)) :
    ((window 0 (radius κ t)).card:ℝ) ≤ 7*t*(t:ℝ)^(-κ) := by
  have hp := zero_lt_one.trans_le ht
  have he : 1 ≤ (t:ℝ)*(t:ℝ)^(-κ) := by
    have hu := one_le_rpow ht (show 0 ≤ 1 + -κ by linarith)
    rwa [rpow_add hp,rpow_one] at hu
  have hr : (radius κ t:ℝ) < 2*t*(t:ℝ)^(-κ)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [window_card]
  push_cast
  linarith

theorem radius_gap (hc : 0 < c) (hb : 0 < B) (hk : 0 < κ) (hk' : κ < 1/(2*B))
    (h : ∀ u : ℝ, |u| ≤ 1 → c*|u|^B ≤ loss u) (hC : 0 < C) :
    ∀ᶠ t : ℝ≥0 in atTop, CutGap t (C*shapeError t) (radius κ t) := by
  have hv := speed_pos
  have h₁ : 1/2 < 1 + -κ*B := by
    rw [lt_div_iff₀ (by positivity)] at hk'
    linarith
  have h₂ := Fields.shape_error_power h₁
    (by positivity : (0:ℝ) < 2*c/((speed+3)*C))
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually h₂,
    radius_small hk,eventually_gt_atTop 0] with t ht hs ht'
  have hp := NNReal.coe_pos.mpr ht'
  have hl := radius_lower κ hp
  have hr := (rpow_pos_of_pos hp _).le.trans hl
  have he := h _ (show |(radius κ t:ℝ)/(2*t)| ≤ 1 by rwa [abs_of_nonneg hr])
  rw [abs_of_nonneg hr] at he
  have hu := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (rpow_pos_of_pos hp _).le hl hb.le) hc.le).trans he
  simp only [id_eq] at ht
  rw [rpow_add hp,rpow_one,rpow_mul hp.le,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at ht
  unfold CutGap
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_left hu hp.le]

theorem radius_atom (hk : κ ≤ 1) (ht : 1 ≤ (t:ℝ)) (k : ℕ) :
    (historyLaw (window 0 (radius κ t)) t).real {r | best r 0 = k} ≤ 2*(t:ℝ)^(-κ/2) := by
  have hp := zero_lt_one.trans_le ht
  apply le_of_mul_le_mul_left _ hp
  apply (atom_bound (by simp) (NNReal.coe_pos.mp hp) k).trans
  rw [div_le_iff₀ (by norm_num),sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hs : ((t:ℝ)^(-κ/2))^2 = (t:ℝ)^(-κ) := by
    rw [← rpow_mul_natCast hp.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)]
  rw [mul_pow,mul_pow,mul_pow,hs]
  apply (mul_le_mul_of_nonneg_left (radius_card hk ht) hp.le).trans
  linarith [show 0 ≤ (t:ℝ)^2 * (t:ℝ)^(-κ) by positivity]

end
end KPZ.Spread
