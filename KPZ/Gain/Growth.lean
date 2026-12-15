module

public import KPZ.Gain.Contraction
public import KPZ.Gain.Lower

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section
open scoped NNReal BigOperators
open Calibration Fields Intervals Comparison.Endpoint

variable {s t : ℝ≥0} {x y : ℤ} {M n i : ℕ} {A r C p : ℝ}

def VarianceSaving : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ ∃ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ≥0 in atTop,
    variance (spatialAverage s (n*s) M) (clocks (n*s)) ≤ ε * n

theorem growth (hv : VarianceSaving) : Response.BetaUpperGrowth := by
  obtain ⟨c,hc,h⟩ := variance_lower
  obtain ⟨M,hM,hn⟩ := hv (c/4) (by positivity)
  obtain ⟨L,hL,hl⟩ := h M hM
  obtain ⟨n,hn,h₂,h₃⟩ := (hn.and_eventually ((eventually_gt_atTop (1:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*L)^2)))).exists
  apply beta_upper_of_contraction (D:=n) (by exact_mod_cast h₂)
  filter_upwards [hn,eventually_ge_atTop (1:ℝ≥0)] with s h' hs
  rw [NNReal.coe_natCast, ← div_le_iff₀ (beta_pos _)]
  rcases le_total (beta (n*s) / beta s) L with hb | hb
  · exact hb.trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      (by rw [mul_comm]; exact Real.le_sqrt_of_sq_le h₃))
  have ht : 1 ≤ (n:ℝ≥0)*s := one_le_mul_of_one_le_of_one_le (by exact_mod_cast h₂.le) hs
  have hu := (hl s (n*s) hs ht hb).trans h'
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hc
  rw [div_pow (√(n:ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hu.trans_eq (by ring)

end
end KPZ.Gain
