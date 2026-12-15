module

public import KPZ.Response.AnnulusLength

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

open Truncation

theorem log_absorb {C s : ℝ} (hC : 0 < C) (hs : 0 < s) (p : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, C*(log (n:ℝ))^p ≤ (n:ℝ)^s := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually
    ((isLittleO_log_rpow_rpow_atTop p hs).def (inv_pos.mpr hC))] with n hn h
  change 1 ≤ (n:ℝ) at hn
  change ‖(log (n:ℝ))^p‖ ≤ C⁻¹ * ‖(n:ℝ)^s‖ at h
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hn) _),
    abs_of_nonneg (rpow_nonneg n.coe_nonneg _),le_inv_mul_iff₀ hC] at h
  exact h

def amplitude (n N : ℝ≥0) (D p : ℝ) := D*(Truncation.scale n+log (2+N))^p

theorem amplitude_small {D p ρ : ℝ} (hD : 1 ≤ D) (hp : 1 ≤ p) (hρ : 0 < ρ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, (N:ℝ) ≤ (n:ℝ)^2 →
      1 ≤ amplitude n N D p ∧ 1+34*amplitude n N D p ≤ (n:ℝ)^ρ := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hD' := zero_lt_one.trans_le hD
  have hp' := zero_lt_one.trans_le hp
  filter_upwards [ht.eventually_ge_atTop 2,(tendsto_log_atTop.comp ht).eventually_ge_atTop 3,
    log_absorb (by positivity : 0 < 35*D*(2:ℝ)^p) hρ (2*p)] with n hn hl h N hN
  change 2 ≤ (n:ℝ) at hn
  change 3 ≤ log (n:ℝ) at hl
  have hn' : 0 < (n:ℝ) := by linarith
  have hl' : 0 < log (n:ℝ) := by linarith
  have h₀ : 1 ≤ Truncation.scale n + log (2+N) :=
    le_add_of_le_of_nonneg (one_le_pow₀ (by linarith))
      (log_nonneg (by linarith [N.coe_nonneg]))
  have h₁ : 1 ≤ amplitude n N D p := one_le_mul_of_one_le_of_one_le hD (one_le_rpow h₀ hp'.le)
  have h₂ : log (2+N) ≤ 3*log (n:ℝ) := by
    have hh : 2+(N:ℝ) ≤ (n:ℝ)^3 := by
      nlinarith only [hN,mul_le_mul_of_nonneg_right hn (sq_nonneg (n:ℝ)),hn]
    simpa [log_pow] using log_le_log (by positivity) hh
  have h₃ : Truncation.scale n + log (2+N) ≤ 2*(log (n:ℝ))^2 := by
    unfold Truncation.scale
    nlinarith
  refine ⟨h₁,(show 1+34*amplitude n N D p ≤ 35*amplitude n N D p by linarith).trans ?_⟩
  apply le_trans _ h
  unfold amplitude
  rw [show (2:ℝ)*p = ((2:ℕ):ℝ)*p by norm_num,rpow_natCast_mul hl'.le,
    mul_assoc (35*D),← mul_rpow (by norm_num) (sq_nonneg _),mul_assoc]
  gcongr

theorem motion_failure {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ n : ℝ≥0 in atTop, (2*⌊(n:ℝ)^2⌋₊+1:ℝ)*(D*exp (-Truncation.scale n)) ≤ failure n := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually_ge_atTop 1,decay (3*D) 64] with n hn h
  change 1 ≤ (n:ℝ) at hn
  have hD' := zero_lt_one.trans_le hD
  have h₁ : 2*⌊(n:ℝ)^2⌋₊+1 ≤ 3*(n:ℝ)^15 := by
    linarith only [one_le_pow₀ hn (n := 2),Nat.floor_le (sq_nonneg (n:ℝ)),
      pow_le_pow_right₀ hn (show 2 ≤ 15 by decide)]
  have h₂ : -Truncation.scale n ≤ -Truncation.scale n/2 := by
    unfold Truncation.scale
    linarith [sq_nonneg (log (n:ℝ))]
  change _ ≤ failure n
  unfold failure small
  rw [inv_pow,inv_pow,← pow_mul,← pow_mul]
  apply le_trans _ h
  rw [show 3*D*(n:ℝ)^15*exp (-Truncation.scale n/2) =
    3*(n:ℝ)^15*(D*exp (-Truncation.scale n/2)) by ring]
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) hD'.le)
    (by positivity) (by positivity)

end Annulus

end Coordinates

end Response

end
end KPZ
