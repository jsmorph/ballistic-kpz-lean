module

public import KPZ.Response.AnnulusFeasible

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

open scoped ENNReal
namespace Grid

variable {g : Ratio} {b m : ℕ} {η : ℝ} (d : Constants g b η) {L F : ℝ}

def coefficient := 13+6*(7+2*d.Q)^2*√d.V.toReal

theorem budget_le (hf : 1 ≤ F) (hm : (m:ℝ) ≤ F) (hL : 0 ≤ L) (hl : L ≤ F) :
    budget d m L F ≤ coefficient d * F^5 := by
  have hf' := zero_lt_one.trans_le hf
  have h₁ : 6*L^2*(F+1) ≤ 12*F^5 := by
    calc
      _ ≤ 6*F^2*(2*F) := by gcongr; linarith
      _ = 12*F^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h₂ : (m:ℝ)*(((7+2*d.Q)*F)^2*√d.V.toReal)*(6*L^2) ≤
      6*(7+2*d.Q)^2*√d.V.toReal*F^5 := by
    calc
      _ ≤ F*(((7+2*d.Q)*F)^2*√d.V.toReal)*(6*F^2) := by gcongr
      _ = _ := by ring
  unfold budget coefficient
  linarith only [h₁,h₂,one_le_pow₀ hf (n := 5)]

theorem budget_small {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ m : ℕ, (2:ℝ)^m ≤ (n:ℝ)^δ →
      budget d m ((log (n:ℝ))^q) ((n:ℝ)^δ) ≤ (n:ℝ)^(δ*6) := by
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually_ge_atTop 1,log_absorb one_pos hδ q,
    ((tendsto_rpow_atTop hδ).comp ht).eventually_ge_atTop (coefficient d)] with n hn hl hc m hm
  change 1 ≤ (n:ℝ) at hn
  change coefficient d ≤ (n:ℝ)^δ at hc
  have hlog := log_nonneg hn
  have h₁ : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  rw [one_mul] at hl
  refine (budget_le d (one_le_rpow hn hδ.le) (h₁.trans hm) (by positivity) hl).trans ?_
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,rpow_mul_natCast n.coe_nonneg,pow_succ' _ 5]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Grid

end Annulus

end Coordinates

end Response

end
end KPZ
