module

public import KPZ.Jump.Control.Current

@[expose] public section

namespace KPZ.GapMove

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set Jump

variable {ν P Q : FieldLaw} {σ : LineLaw} {τ : Time}
  {a b c d e l p q r s t u v x y z g δ ε M B C : ℝ} {i j k L N : ℕ}

theorem log_tail (hC : 0 < C) (N : ℕ) :
    ∀ᶠ t : ℝ in atTop, C * exp (-(log t)^2) ≤ 1/t^N := by
  filter_upwards [eventually_ge_atTop C,tendsto_log_atTop.eventually_ge_atTop (↑(N+1:ℕ):ℝ)]
    with t ht hl
  have ht₀ := hC.trans_le ht
  have hh : (↑(N+1:ℕ):ℝ)*log t ≤ (log t)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hl ((Nat.cast_nonneg _).trans hl)
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hh)) hC.le).trans ?_
  rw [exp_neg,exp_nat_mul,exp_log ht₀,pow_succ]
  field_simp
  exact ht

theorem polynomial_count (ht : 3 ≤ t) (hM : 0 ≤ M) (hm : 2*M ≤ t^L) (k : ℕ) :
    (count M (1/t^k):ℝ) ≤ t^(L+k+1) := by
  have ht' : 1 ≤ t := by linarith
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*M/(1/t^k) by positivity)
  unfold count
  simp only [one_div,div_inv_eq_mul] at h ⊢
  push_cast
  rw [pow_succ]
  have he : 2*M*t^k ≤ t^(L+k) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  linarith only [h,he,one_le_pow₀ ht' (n := L+k),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ t^(L+k) by positivity)]

theorem union_rate (hC : 0 < C) (L k N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ M : ℝ, 0 ≤ M → 2*M ≤ t^L →
      (count M (1/t^k):ℝ) * (C * exp (-(log t)^2)) ≤ 1/t^N := by
  filter_upwards [log_tail hC (L+k+1+N),eventually_ge_atTop (3:ℝ)]
    with t hv ht M hM hm
  exact (mul_le_mul (polynomial_count ht hM hm k) hv (by positivity) (by positivity)).trans_eq
    (by rw [pow_add t (L+k+1) N];field_simp)

def tolerance (τ : Time) (g : ℝ) := √g * (log (1/τ.val))^2

theorem tolerance_nonneg (τ : Time) (g : ℝ) : 0 ≤ tolerance τ g := by
  unfold tolerance
  positivity

theorem tolerance_at (hτ : AtScale t τ) (ht : 0 < t) :
    tolerance τ (buffer t) = (1/t^9) * (30*log t)^2 := by
  unfold tolerance buffer
  rw [show 1/t^18 = (1/t^9)^2 by ring,sqrt_sq (by positivity),hτ,one_div_one_div,log_pow]
  norm_num

theorem bound_parameter (hC : 0 < C) (p : ℝ) :
    ∀ᶠ t : ℝ in atTop, C*((log t)^2)^p ≤ t := by
  filter_upwards [polylog ((↑(2:ℕ):ℝ)*p) hC zero_lt_one zero_lt_one,
    eventually_ge_atTop (1:ℝ)] with t hv ht
  rwa [one_mul,rpow_natCast_mul (log_nonneg ht),rpow_one] at hv

end
end KPZ.GapMove
