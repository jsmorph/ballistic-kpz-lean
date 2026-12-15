module

public import KPZ.ShortRows.Index

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Response Response.Coordinates

structure Span (K : ℕ) (s r : ℝ≥0) : Prop where
  count : 1 ≤ K
  time : 1 ≤ s
  start : K*(s:ℝ) ≤ r
  stop : (r:ℝ) ≤ 2*K*s

variable {D δ H e : ℝ} {K : ℕ} {r s : ℝ≥0}

namespace Span

theorem pos (h : Span K s r) : 0 < s := zero_lt_one.trans_le h.time

theorem le (h : Span K s r) : s ≤ r :=
  NNReal.coe_le_coe.mp ((le_mul_of_one_le_left s.coe_nonneg
    (show 1 ≤ (K:ℝ) by exact_mod_cast h.count)).trans h.start)

theorem low (h : Span K s r) : (K:ℝ) ≤ (r:ℝ)/s :=
  (le_div_iff₀ (NNReal.coe_pos.mpr h.pos)).mpr h.start

theorem high (h : Span K s r) : (r:ℝ)/s ≤ 2*K :=
  (div_le_iff₀ (NNReal.coe_pos.mpr h.pos)).mpr h.stop

theorem W (h : Span K s r) : spatialWidth r ≤ 2*K*spatialWidth s := by
  have hp := NNReal.coe_pos.mpr h.pos
  have ht := h.pos.trans_le h.le
  have hh := (spatialWidth_ratio h.pos h.le).1
  rw [div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (spatialWidth_pos ht)] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_le_mul_of_nonneg_right h.stop (spatialWidth_pos h.pos).le]

end Span

namespace Recipe

variable {P : Recipe D}

theorem large.charge (h : P.large (base K)) : 1 ≤ P.charge K :=
  h.next.next.score

theorem small_ratio (P : Recipe D) (he : 0 < e) :
    ∀ᶠ K : ℕ in atTop, ∀ ⦃s r⦄, Span K s r →
      100*(P.charge K*beta s) ≤ e*beta r ∧
      20*(P.reach*spatialWidth s) ≤ e*spatialWidth r := by
  obtain ⟨c,α,hc,hα,hb⟩ := beta_growth
  have hr := zero_lt_one.trans_le P.reach_ge
  have hh : 0 < e*c/(100*P.reach) := by positivity
  filter_upwards [P.large_atTop,P.charge_small hα hh] with K hK h s r hsr
  have h₁ := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg K) hsr.low hα.le) hc.le).trans (hb s r hsr.time hsr.le)
  rw [le_div_iff₀ (beta_pos _)] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  have h₂ : 100*P.reach*(P.charge K*beta s) ≤ e*beta r := by
    linarith only [mul_le_mul_of_nonneg_left h₁ he.le,
      mul_le_mul_of_nonneg_right h (beta_pos s).le]
  have h₃ : 100*P.reach*beta s ≤ e*beta r := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hK.charge
      (show 0 ≤ 100*P.reach*beta s from by have := beta_pos s; positivity)]
  refine ⟨?_,?_⟩
  · have := beta_pos s
    have := zero_lt_one.trans_le hK.charge
    linarith only [h₂,mul_le_mul_of_nonneg_right P.reach_ge
      (show 0 ≤ P.charge K*beta s by positivity)]
  have hw := spatialWidth_pos (hsr.pos.trans_le hsr.le)
  have ht := (spatialWidth_ratio hsr.pos hsr.le).2
  rw [div_le_div_iff₀ hw (beta_pos _)] at ht
  apply le_of_mul_le_mul_right _ (beta_pos r)
  linarith only [mul_le_mul_of_nonneg_left ht hr.le, mul_le_mul_of_nonneg_right h₃ hw.le,
    mul_pos he (mul_pos hw (beta_pos r))]

theorem penalty (hδ : 0 < δ) (D H : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ s : ℝ≥0 in atTop, ∀ ⦃r⦄, Span K s r →
      (20+10*D+2*H)*beta r ≤ δ*price s*spatialWidth r := by
  obtain ⟨c,α,hc,hα,hw⟩ := Band.width_growth
  have ht := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (2*(20+10*D+2*H)/(δ*c))] with K hK
  filter_upwards [hw] with s hh r hs
  have h₁ := hK.trans (rpow_le_rpow (Nat.cast_nonneg K) hs.low hα.le)
  rw [div_le_iff₀ (mul_pos hδ hc)] at h₁
  have h₂ := hh _ hs.le
  have hv := spatialWidth_pos hs.pos
  have hb := beta_pos r
  apply le_of_mul_le_mul_right _ hv
  rw [mul_assoc (δ*price s),mul_comm (spatialWidth r),← mul_assoc,
    mul_assoc δ,price_width hs.pos]
  linarith only [mul_le_mul_of_nonneg_left h₂ hδ.le,
    mul_le_mul_of_nonneg_right h₁ (mul_pos hb hv).le]

theorem many (he : 0 < e) (D H : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ s : ℝ≥0 in atTop, ∀ ⦃r⦄, Span K s r →
      100*(H+D+1)*(D+1)*beta r ≤ e*beta s*K := by
  obtain ⟨α,hα,_,h⟩ := Diameter.scale_gain angular_contraction
  have ht := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (800*(H+D+1)*(D+1)/e)] with K hK
  filter_upwards [h] with s hh r hs
  have h₁ := hK.trans (rpow_le_rpow (Nat.cast_nonneg K) hs.low hα.le)
  rw [div_le_iff₀ he] at h₁
  have h₂ := (hh _ hs.le).2
  linarith only [mul_le_mul_of_nonneg_right h₁ (beta_pos r).le,
    mul_le_mul_of_nonneg_left h₂ he.le,
    mul_le_mul_of_nonneg_right hs.high (mul_pos he (beta_pos s)).le]

end Recipe

end
end KPZ.ShortRows
