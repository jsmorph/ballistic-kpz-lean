module

public import KPZ.Response.ShellLog

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

variable {C p A B Z u H c γ : ℝ} {s t R : ℝ≥0}

def multiplier (A p γ : ℝ) := 1 + A / (2*γ/p)

theorem multiplier_pos (hA : 0 < A) (hp : 0 < p) (hg : 0 < γ) :
    0 < multiplier A p γ := by unfold multiplier; positivity

theorem logarithmic (hu : 1 ≤ u) (hA : 0 < A) (hp : 0 < p) (hg : 0 < γ) (hB : 1 ≤ B) :
    (B + A*log u)^p ≤ (multiplier A p γ)^p * B^p * u^(2*γ) := by
  let δ := 2*γ/p
  have hδ : 0 < δ := by unfold δ; positivity
  have h₀ := zero_lt_one.trans_le hu
  have hb := zero_lt_one.trans_le hB
  have hU := one_le_rpow hu hδ.le
  have hh : B + A*log u ≤ multiplier A p γ * B * u^δ := by
    have h₁ := log_le_rpow_div h₀.le hδ
    have h₂ : A*log u ≤ A/δ*u^δ := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h₁ hA.le
    change _ ≤ (1+A/δ)*B*u^δ
    linarith only [h₂,le_mul_of_one_le_right hb.le hU,
      mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ A/δ*u^δ)]
  have he := rpow_le_rpow (add_nonneg hb.le (mul_nonneg hA.le (log_nonneg hu))) hh hp.le
  have hm := multiplier_pos hA hp hg
  rwa [mul_rpow (by positivity) (by positivity),mul_rpow hm.le hb.le,← rpow_mul h₀.le,
    show δ*p = 2*γ from div_mul_cancel₀ _ hp.ne'] at he

theorem time_gain (hc : 0 < c) (hg : 0 < γ) (ht : 1 ≤ t) (hs : t ≤ s) (hR : s ≤ R)
    (hH : (t:ℝ) ≤ H) (h : c*((R:ℝ)/t)^(4*γ) ≤ beta R/beta t) :
    ((R:ℝ)/t)^(2*γ)*beta t ≤ c⁻¹*beta R*(H/R)^γ*((s:ℝ)/R)^γ := by
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have hs' := NNReal.coe_pos.mpr ((zero_lt_one.trans_le ht).trans_le hs)
  have hr' := NNReal.coe_pos.mpr ((zero_lt_one.trans_le ht).trans_le (hs.trans hR))
  have hb := beta_pos R
  have ht₀ := beta_pos t
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hH hr'.le) hg.le)
      (by positivity : 0 ≤ c⁻¹*beta R))
    (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (NNReal.coe_le_coe.mpr hs) hr'.le) hg.le) (by positivity) (by have := ht'.trans_le hH; positivity))
  rw [mul_assoc (c⁻¹*beta R),← rpow_add (by positivity),← two_mul,
    show (t:ℝ)/R = ((R:ℝ)/t)⁻¹ from (inv_div ..).symm,inv_rpow (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hc]
  rw [le_div_iff₀ ht₀,show 4*γ = 2*γ+2*γ by ring,rpow_add (by positivity)] at h
  linarith only [h]

def charge (C A p c γ : ℝ) := C*(multiplier A p γ)^p*c⁻¹

theorem charge_pos (hC : 1 ≤ C) (hA : 0 < A) (hp : 1 ≤ p) (hc : 0 < c) (hg : 0 < γ) :
    0 < charge C A p c γ := by
  have hm := multiplier_pos hA (zero_lt_one.trans_le hp) hg
  have hc' := zero_lt_one.trans_le hC
  unfold charge
  positivity

theorem cost (hC : 1 ≤ C) (hA : 0 < A) (hp : 1 ≤ p) (hB : 1 ≤ B)
    (hc : 0 < c) (hg : 0 < γ) (ht : 1 ≤ t) (hs : t ≤ s) (hR : s ≤ R)
    (hH : (t:ℝ) ≤ H) (h : c*((R:ℝ)/t)^(4*γ) ≤ beta R/beta t) :
    C*(B + A*log ((R:ℝ)/t))^p*beta t ≤
      charge C A p c γ * B^p * beta R * (H/R)^γ * ((s:ℝ)/R)^γ := by
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have hu := (one_le_div ht').mpr (NNReal.coe_le_coe.mpr (hs.trans hR))
  have hc' := zero_lt_one.trans_le hC
  have hb := zero_lt_one.trans_le hB
  have hm := multiplier_pos hA (zero_lt_one.trans_le hp) hg
  have h₁ := logarithmic hu hA (zero_lt_one.trans_le hp) hg hB
  have h₂ := time_gain hc hg ht hs hR hH h
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hc'.le)
    (beta_pos t).le).trans ?_
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ C*(multiplier A p γ)^p*B^p)]

end Shell

end Coordinates

end Response

end
end KPZ
