module

public import KPZ.Response.AnnulusPowers
public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

theorem eventually_large {ρ : ℝ} (hρ : 0 < ρ) {P : ℝ≥0 → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ t : ℝ≥0, (n:ℝ)^ρ ≤ t → P t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [((tendsto_rpow_atTop hρ).comp ht).eventually_ge_atTop T]
    with n hn t ht using hT t (NNReal.coe_le_coe.mp (hn.trans ht))

theorem polylog_slack {ρ : ℝ} (hρ : 0 < ρ) (q : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ t : ℝ≥0, 1 ≤ t → (n:ℝ)^ρ ≤ t →
      (log (n:ℝ))^q ≤ beta t := by
  obtain ⟨c,u,hc,hu,h⟩ := beta_growth
  filter_upwards [log_absorb (inv_pos.mpr hc) (mul_pos hρ hu) q] with n hn t ht hlo
  have h₁ := h 1 t le_rfl ht
  rw [NNReal.coe_one,div_one] at h₁
  rw [inv_mul_le_iff₀ hc,rpow_mul n.coe_nonneg] at hn
  exact hn.trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hlo hu.le) hc.le).trans
      (h₁.trans (div_le_self (beta_pos _).le (beta_one_le 1))))

theorem feasible (g : Ratio) {D p ρ : ℝ} (hD : 1 ≤ D) (hp : 1 ≤ p)
    (hρ : 0 < ρ) (q : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ (m : ℕ) (r : ℕ → ℝ≥0), Schedule g r →
      (n:ℝ)^ρ ≤ 2^m → (2:ℝ)^m ≤ r 0 →
      ∀ N : ℝ≥0, (N:ℝ) ≤ (n:ℝ)^2 → Scales g r m (amplitude n N D p) ((log (n:ℝ))^q) := by
  have hA : 0 < 2*g.A := by linarith only [g.step.factor]
  obtain ⟨δ,hδ,hc⟩ := angular_contraction.cone hA zero_le_one
  filter_upwards [eventually_large hρ (shrink_at g),
    eventually_large hρ ((spatialWidth_tendsto beta_growth).eventually_ge_atTop 1),
    eventually_large hρ hc,amplitude_small hD hp hρ,
    amplitude_small hD hp (mul_pos hρ hδ),polylog_slack hρ q]
    with n hs hw hc h₁ h₂ hl m r hr hm hlo N hN
  obtain ⟨hA,hB⟩ := h₁ N hN
  have h := hm.trans hlo
  have h₃ : amplitude n N D p ≤ (r 0:ℝ)^δ := by
    have ht := (h₂ N hN).2
    rw [rpow_mul n.coe_nonneg] at ht
    exact le_trans (by linarith only [ht,hA] : amplitude n N D p ≤ ((n:ℝ)^ρ)^δ)
      (rpow_le_rpow (by positivity) h hδ.le)
  refine ⟨hr,hs _ h _ hr le_rfl,zero_le_one.trans hA,hB.trans hm,
    hw _ h,hl _ hr.unit h,?_⟩
  have hh := hc _ h _ hA h₃
  rw [rpow_one] at hh
  linarith only [hh]

end Annulus

end Coordinates

end Response

end
end KPZ
