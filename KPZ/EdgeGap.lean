module

public import KPZ.TiltLower
public import KPZ.SpeedBound

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal
noncomputable section

theorem tiltSpeed_of_exp (p : ℝ) {z C r : ℝ} (hz : 0 ≤ z) (hC : 0 < C)
    (h : ∀ t : ℝ≥0, (∫ ω, exp (z * tilted p 0 ω) ∂clocks t) ≤ C * exp (r*t)) :
    z * tiltSpeed p ≤ r := by
  have ht := ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop (log C)).add_const r
  rw [zero_add] at ht
  apply le_of_tendsto_of_tendsto ((tilt_limit p).const_mul z) ht
  filter_upwards [eventually_gt_atTop 0] with t hp
  have hu := (le_log_iff_exp_le (mul_pos hC (exp_pos _))).mpr
    ((tiltMean_jensen p t hz).trans (h t))
  rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at hu
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_right hu t.coe_nonneg).trans_eq
  rw [add_div,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr hp).ne']
  rfl

theorem tiltSpeed_one : tiltSpeed 1 ≤ (247/250) / log (7/5) := by
  obtain ⟨C,hC,h⟩ := tilted_growth
  rw [le_div_iff₀ (show 0 < log (7/5) from Tilt.log_pos),mul_comm]
  exact tiltSpeed_of_exp 1 Tilt.log_pos.le hC (fun t => (h t).2)

theorem rate_log_lt : (247/250) / log (7/5) < 2.94 := by
  have h : (247 : ℝ) / 735 < log (7/5) := by
    apply (lt_log_iff_exp_lt (by norm_num)).mpr
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (show 0 < 5 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [div_lt_iff₀ (show 0 < log (7/5) from Tilt.log_pos)]
  linarith

theorem profile_edge {a : ℝ} (ha : |a| ≤ 1) : profile a + |a| ≤ tiltSpeed 1 := by
  have he : profile |a| = profile a := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,profile_even]
  have hl := (le_dual 1 (a := |a|) (by rwa [abs_abs])).trans (dual_le_tiltSpeed 1)
  rwa [he,one_mul] at hl

/-- Proposition 4.1. -/
theorem edge_gap :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
      (∫ ω, exp (log (7/5) * tilted (-1) 0 ω) ∂clocks t) =
        (∫ ω, exp (log (7/5) * tilted 1 0 ω) ∂clocks t) ∧
      (∫ ω, exp (log (7/5) * tilted 1 0 ω) ∂clocks t) ≤ C * exp (247/250*t)) ∧
    (∀ a : ℝ, |a| ≤ 1 → profile a + |a| ≤ tiltSpeed 1) ∧
    tiltSpeed 1 ≤ (247/250) / log (7/5) ∧
    (247/250) / log (7/5) < 2.94 ∧ (2.94 : ℝ) < speed + 1 :=
  ⟨tilted_growth,fun _ => profile_edge,tiltSpeed_one,rate_log_lt,by linarith [speed_lower_ten]⟩

end
end KPZ
