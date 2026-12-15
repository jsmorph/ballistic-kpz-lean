module

public import KPZ.Response.ShellOptimal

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

namespace Descent

variable (g : Descent) (d : ComparisonData) (n : ℕ)

def fraction := (g.K:ℝ)⁻¹^n
def low := g.fraction n/32
def high := 16*g.fraction n
def rate := max (1/2:ℝ) ((g.K:ℝ)⁻¹ ^ d.γ)

theorem fraction_pos : 0 < g.fraction n := pow_pos (inv_pos.mpr g.pos) _
theorem low_pos : 0 < g.low n := div_pos (g.fraction_pos n) (by norm_num)
theorem high_pos : 0 < g.high n := mul_pos (by norm_num) (g.fraction_pos n)

theorem rate_ge : 1/2 ≤ g.rate d := le_max_left _ _
theorem rate_pos : 0 < g.rate d := lt_of_lt_of_le (by norm_num) (g.rate_ge d)
theorem rate_lt : g.rate d < 1 := max_lt (by norm_num)
  (rpow_lt_one (inv_pos.mpr g.pos).le (inv_lt_one_of_one_lt₀ g.one) d.decay)

theorem fraction_succ : g.fraction (n+1) = g.fraction n/g.K := by
  rw [fraction,pow_succ,← fraction,div_eq_mul_inv]

theorem high_le : g.high n ^ d.γ ≤ 16^d.γ*g.rate d^n := by
  rw [high,mul_rpow (by norm_num) (g.fraction_pos n).le,fraction,
    ← rpow_natCast_mul (inv_pos.mpr g.pos).le,mul_comm (n:ℝ),
    rpow_mul_natCast (inv_pos.mpr g.pos).le]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n) (by positivity)

theorem error_le {B M : ℝ} (hB : 0 ≤ B) (hM : 24*d.budget B*16^d.γ ≤ M) :
    4*(3*(d.budget B*g.high n^d.γ)) ≤ M*g.rate d^(n+1) := by
  have hp := d.budget_pos hB
  have hm : 0 ≤ M := le_trans (by positivity) hM
  have hr := pow_nonneg (g.rate_pos d).le n
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (g.high_le d n) hp.le,
    mul_le_mul_of_nonneg_right hM hr,
    mul_le_mul_of_nonneg_left (g.rate_ge d) (mul_nonneg hm hr)]

theorem half (M : ℝ) (hM : 0 ≤ M) :
    M*g.rate d^n ≤ 2*(M*g.rate d^(n+1)) := by
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (g.rate_ge d)
    (mul_nonneg hM (pow_nonneg (g.rate_pos d).le n))]

structure Ready (B : ℝ) (r : ℝ≥0) : Prop where
  time : g.K ≤ g.low n * r
  tilt : g.A * (2*B*spatialWidth r) ≤ (g.low n*r)/2
  expense : d.budget B*g.high n^d.γ*beta r ≤ (g.low n*r)/2

theorem ready (B : ℝ) : ∀ᶠ r : ℝ≥0 in atTop, g.Ready d n B r := by
  filter_upwards [((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop
    (g.low_pos n)).eventually_ge_atTop (g.K:ℝ),
    angle_le (g.A*(2*B)) (half_pos (g.low_pos n)),
    beta_le (d.budget B*g.high n^d.γ) (half_pos (g.low_pos n))] with r h₁ h₂ h₃
  exact ⟨h₁,by linarith only [h₂],by linarith only [h₃]⟩

end Descent

end Shell

end Coordinates

end Response

end
end KPZ
