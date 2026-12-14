module

public import KPZ.Fields.FanParameter

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

namespace Fan

variable {t : ℝ≥0} {p C u : ℝ}

theorem beta_decay (hg : BetaGrowth) :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧ ∀ t : ℝ≥0, ∀ n k : ℕ, n ≤ k →
      1 ≤ duration t k → beta (duration t k) ≤ A * r^n * beta t := by
  obtain ⟨c,η,hc,hη,h⟩ := hg
  let r := ((2 : ℝ)^η)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) hη)
  refine ⟨c⁻¹,r,by positivity,hr,hr',?_⟩
  intro t n k hn ht
  have hd := duration_le t k
  have hp := NNReal.coe_pos.mpr (zero_lt_one.trans_le (ht.trans hd))
  have he := h _ t ht hd
  rw [duration_real,div_div_cancel₀ hp.ne',← rpow_natCast_mul (by norm_num),mul_comm (k : ℝ),
    rpow_mul_natCast (by norm_num),le_div_iff₀ (beta_pos _)] at he
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hr'.le hn) (by positivity : 0 ≤ c⁻¹)) (beta_pos t).le)
  unfold r
  rw [inv_pow,← mul_inv,le_inv_mul_iff₀ (by positivity)]
  exact he

private theorem summable_cost {r : ℝ} (hr : 0 < r) (hr' : r < 1) (d : ℕ) :
    Summable (fun n : ℕ => r^n * ((n : ℝ)+1)^d) := by
  have h := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one d (r := r) (by rwa [norm_eq_abs,abs_of_pos hr]))
  apply (h.mul_right r⁻¹).congr
  intro n
  rw [Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc,mul_assoc,mul_inv_cancel₀ hr.ne',
    mul_one,mul_comm]

theorem cost_weights (hg : BetaGrowth) (hC : 0 < C) (hp : 0 < p) :
    ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧ Summable f ∧ ∀ (t : ℝ≥0) (u : ℝ), 1 ≤ u →
      ∀ n k : ℕ, n ≤ k → 1 ≤ duration t k →
        C * beta (duration t k) * (parameter u n)^p ≤ f n * (beta t * u^p) := by
  obtain ⟨A,r,hA,hr,hr',hh⟩ := beta_decay hg
  let K := C*A*(1+log 8)^p
  have hl : 0 ≤ log 8 := log_nonneg (by norm_num)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨fun n => K * (r^n*((n : ℝ)+1)^⌈p⌉₊),fun n => by positivity,
    (summable_cost hr hr' _).mul_left _,?_⟩
  intro t u hu n k hn hk
  have hb := beta_pos t
  have hu' := (zero_lt_one.trans_le hu).trans_le (parameter_ge u n)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (hh t n k hn hk) hC.le)
    (parameter_power hp hu n) (by positivity) (by positivity))
  unfold K
  exact le_of_eq (by ring)

def failWeight (C : ℝ) (n : ℕ) := 40*C*(1/2)^n

theorem fail_weight (C u : ℝ) (n : ℕ) :
    40 * 4^n * (C * exp (-(parameter u n))) = failWeight C n * exp (-u) := by
  unfold failWeight
  rw [mul_assoc (40 : ℝ),mul_left_comm _ C,parameter_exp]
  ring

theorem fail_sum (hC : 0 < C) (N : ℕ) :
    ∑ n ∈ Finset.range N, failWeight C n ≤ 80*C := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have he := h.sum_le_tsum (Finset.range N) fun i _ => by positivity
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)] at he
  unfold failWeight
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end Fan

end
end KPZ.Fields
