module

public import KPZ.Baseline.Tail
public import KPZ.Response.TailMoments

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance Response

variable {p u A : ℝ}

theorem prefactor (hp : 1 ≤ p) :
    (1+2^⌈p⌉₊*6*shellSum)^p⁻¹ ≤ 4*(1+6*shellSum) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hs := shellSum_pos
  have hm : (⌈p⌉₊:ℝ)*p⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp₀]
    linarith [Nat.ceil_lt_add_one hp₀.le]
  have hu := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := ⌈p⌉₊)
  calc
    _ ≤ (2^⌈p⌉₊*(1+6*shellSum))^p⁻¹ := rpow_le_rpow (by positivity)
      (by linarith only [hu]) (by positivity)
    _ = (2:ℝ)^((⌈p⌉₊:ℝ)*p⁻¹)*(1+6*shellSum)^p⁻¹ := by
      rw [mul_rpow (by positivity) (by positivity),rpow_mul (by norm_num),rpow_natCast]
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by norm_num)
      · exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hm).trans_eq (by norm_num)
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (show 1 ≤ 1+6*shellSum by linarith) (inv_le_one_of_one_le₀ hp)

theorem residual_power (n : ℕ) (hu : 1 ≤ u) :
    6*residual (24*(n+2)*u) ≤ 6/u^(n+2) := by
  have h₀ := zero_lt_one.trans_le hu
  rw [div_eq_mul_inv,residual,← exp_log (show 0 < u^(n+2) by positivity),
    log_pow,← exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_monotone
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₀)
    (show 0 ≤ (n:ℝ)+2 by positivity),Nat.cast_nonneg (α:=ℝ) n]

def constant := 4*(1+6*shellSum)*96

theorem constant_pos : 0 < constant := by unfold constant; have := shellSum_pos; positivity

theorem norm_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hA : 0 < A)
    (h : ∀ u : ℝ, 1 ≤ u → Except μ (6*residual u) fun ω => |f ω| ≤ A*u)
    (hp : 1 ≤ p) :
    NormBound μ f (ENNReal.ofReal p) (constant*p*A) := by
  let n := ⌈p⌉₊
  have hp₀ := zero_lt_one.trans_le hp
  have hn : 0 < n := Nat.ceil_pos.mpr hp₀
  have hn' : (1:ℝ)*(ENNReal.ofReal p).toReal ≤ n := by
    rw [ENNReal.toReal_ofReal hp₀.le,one_mul]
    exact Nat.le_ceil _
  let B := 24*((n:ℝ)+2)*A
  have hb : 0 < B := by unfold B;positivity
  have hi (u : ℝ) (hu : 1 ≤ u) :
      μ.real {ω | u^(1:ℝ)*B < |f ω|} ≤ 6/u^(n+2) := by
    have hz : 1 ≤ 24*((n:ℝ)+2)*u :=
      one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hu
    have he := h _ hz
    simp only [Comparison.Endpoint.Except,not_le] at he
    rw [rpow_one,show u*B = A*(24*((n:ℝ)+2)*u) by unfold B;ring]
    exact he.trans (residual_power n hu)
  apply (norm_of_tail (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_ne_top hn hn' hb
    (by norm_num : (0:ℝ)<6) hf hi).mono
  rw [ENNReal.toReal_ofReal hp₀.le]
  have hb' : B ≤ 96*p*A := mul_le_mul_of_nonneg_right
    (by unfold n; linarith [Nat.ceil_lt_add_one hp₀.le]) hA.le
  exact (mul_le_mul (prefactor hp) hb' hb.le
    (by have := shellSum_pos;positivity)).trans_eq (by unfold constant;ring)

end
end KPZ.Baseline
