module

public import KPZ.Fields.FanTime
public import KPZ.Fields.Near

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

namespace Fan

variable {t : ℝ≥0} {n k : ℕ} {u δ : ℝ}

def parameter (u : ℝ) (n : ℕ) := u + n * log 8

theorem parameter_ge (u : ℝ) (n : ℕ) : u ≤ parameter u n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))

theorem parameter_exp (u : ℝ) (n : ℕ) :
    4^n * exp (-parameter u n) = (1/2)^n * exp (-u) := by
  unfold parameter
  rw [neg_add,exp_add,exp_neg (_ * log 8),exp_nat_mul,exp_log (by norm_num),
    ← inv_pow,mul_comm (exp (-u)),← mul_assoc,← mul_pow]
  norm_num

theorem parameter_le (ht : 1 ≤ t) (hn : n ≤ depth t) (u : ℝ) :
    parameter u n ≤ u + 2*log t := by
  have hh : n * log 4 ≤ log t := by
    have h := log_le_log (by positivity) (depth_le ht hn)
    rwa [log_pow] at h
  have hl : log 8 ≤ 2*log 4 := by
    rw [two_mul,← log_mul (by norm_num) (by norm_num)]
    exact log_le_log (by norm_num) (by norm_num)
  unfold parameter
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

theorem long_durations {P : ℝ≥0 → Prop} (h : ∀ᶠ s in atTop, P s) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ n ≤ depth t, P (duration t n) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  have hs := tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_ge_atTop 1,hs.eventually_ge_atTop (R : ℝ)] with t ht hr n hn
  exact hR _ (NNReal.coe_le_coe.mp (hr.trans (duration_lower ht hn)))

theorem parameter_limit (hδ : 0 < δ) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, u ≤ (t : ℝ)^(δ/4) →
      ∀ n ≤ depth t, ∀ k ≤ depth t, parameter u n ≤ (duration t k : ℝ)^δ := by
  have he : 0 < δ/4 := by positivity
  have htend := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop he).comp htend |>.eventually_ge_atTop 2,
    htend.eventually ((isLittleO_log_rpow_atTop he).def (by norm_num : (0 : ℝ) < 1/2))]
    with t ht hs hl u hu n hn k hk
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp := zero_lt_one.trans_le ht'
  change 2 ≤ (t : ℝ)^(δ/4) at hs
  simp only [id_eq,norm_eq_abs,abs_of_nonneg (log_nonneg ht'),
    abs_of_pos (rpow_pos_of_pos hp _)] at hl
  apply (parameter_le ht hn u).trans
  apply le_trans _ (rpow_le_rpow (sqrt_nonneg _) (duration_lower ht hk) hδ.le)
  rw [sqrt_eq_rpow,← rpow_mul hp.le,show (1/2 : ℝ)*δ = δ/4 + δ/4 by ring,rpow_add hp]
  nlinarith

theorem parameter_power {p : ℝ} (hp : 0 < p) (hu : 1 ≤ u) (n : ℕ) :
    (parameter u n)^p ≤ u^p * ((1+log 8)^p * ((n : ℝ)+1)^⌈p⌉₊) := by
  have hl : 0 ≤ log 8 := log_nonneg (by norm_num)
  have hn : (1 : ℝ) ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hu' := zero_lt_one.trans_le hu
  have he : parameter u n ≤ u * ((1+log 8)*((n : ℝ)+1)) := by
    unfold parameter
    have hh := le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hl) hu
    linarith [mul_nonneg hu'.le hl,mul_nonneg hu'.le (Nat.cast_nonneg (α := ℝ) n)]
  apply (rpow_le_rpow (hu'.le.trans (parameter_ge _ _)) he hp.le).trans
  rw [mul_rpow hu'.le (by positivity),mul_rpow (by positivity) (by positivity)]
  have h := rpow_le_rpow_of_exponent_le hn (Nat.le_ceil p)
  rw [rpow_natCast] at h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

end Fan

end
end KPZ.Fields
