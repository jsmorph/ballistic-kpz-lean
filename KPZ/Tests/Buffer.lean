module

public import KPZ.Tests.Moments

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def buffer (P : ℕ) := 4*nodeRadius P

def bufferScale (P R : ℕ) : ℝ :=
  ((2*(R:ℝ)+1)*(1+2*max (budgetBound P (buffer P)) 1)) ^ ((12:ℝ)⁻¹)

def bufferError (P T R : ℕ) : ℝ := bufferScale P R * (T+1:ℝ) ^ ((12:ℝ)⁻¹)

theorem buffer_pos (P : ℕ) : 0 < buffer P := by
  unfold buffer nodeRadius Junction.radius
  omega

theorem buffer_wide (P : ℕ) : 3*P+2 ≤ buffer P := by
  unfold buffer nodeRadius Junction.radius
  omega

theorem bufferScale_pos (P R : ℕ) : 0 < bufferScale P R := by
  unfold bufferScale
  positivity

theorem bufferError_pos (P T R : ℕ) : 0 < bufferError P T R := by
  have := bufferScale_pos P R
  unfold bufferError
  positivity

theorem bufferError_pow (P T R : ℕ) : bufferError P T R^12 =
    (2*(R:ℝ)+1)*(1+2*max (budgetBound P (buffer P)) 1)*(T+1:ℝ) := by
  rw [bufferError,bufferScale,mul_pow]
  congr 1 <;> exact Real.rpow_inv_natCast_pow (by positivity) (by decide : (12:ℕ) ≠ 0)

theorem buffer_growth (P R : ℕ) :
    Tendsto (fun T : ℕ => bufferError P T R / T) atTop (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have hj : Tendsto (fun T : ℕ => (T+1:ℝ)) atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) h
  have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1-(12:ℝ)⁻¹ by norm_num)).comp hj)
  have hv : Tendsto (fun T : ℕ => ((T+1:ℝ) ^ ((12:ℝ)⁻¹)) / (T+1)) atTop (𝓝 0) := by
    refine hu.congr' (Eventually.of_forall fun T => ?_)
    simp only [Function.comp_apply,neg_sub]
    rw [Real.rpow_sub (by positivity),Real.rpow_one]
  have hx : Tendsto (fun T : ℕ => (T+1:ℝ)/T) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add h.inv_tendsto_atTop
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T ht'
    rw [Pi.inv_apply,add_div,div_self (by positivity : (T:ℝ) ≠ 0),one_div]
  have ht := ((hv.mul hx).const_mul (bufferScale P R))
  rw [zero_mul,mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun T => ?_)
  rw [div_mul_div_cancel₀ (by positivity : (T+1:ℝ) ≠ 0)]
  exact (mul_div_assoc _ _ _).symm

variable {c : Setup} {P T R J : ℕ}

theorem budget_int (c : Setup) (P T p : ℕ) (z : Point) :
    Integrable (fun ω => c.localBudget P T z ω^p) (inputs c.Λ) := by
  obtain ⟨M,hM⟩ := c.localBudget_bounded P T
  exact int_power (c.localBudget_measurable _ _ _) (c.localBudget_nonneg _ _ _) (hM _) _

theorem budget_twelfth (c : Setup) (P T : ℕ) (z : Point) :
    ∫ ω, c.localBudget P T z ω^12 ∂inputs c.Λ ≤ 1+2*max (budgetBound P T) 1 :=
  power_moment (c.localBudget_nonneg _ _ _) (budget_int _ _ _ _ _)
    (n := 32) (fun _ hu => c.localBudget_tail _ _ _ hu) (by decide) (by decide)

namespace Policy

variable (a : Policy c P T R)

def extra (ω : Inputs) := c.localBudget P (buffer P) (finish T (a.j ω)) ω

theorem extra_nonneg (ω : Inputs) : 0 ≤ a.extra ω := c.localBudget_nonneg _ _ _ _

theorem extra_measurable : Measurable a.extra :=
  measurable_choice (F := fun j => c.localBudget P (buffer P) (finish T j))
    a.mj fun _ => c.localBudget_measurable _ _ _

theorem extra_integrable_power (p : ℕ) : Integrable (fun ω => a.extra ω^p) (inputs c.Λ) := by
  obtain ⟨M,hM⟩ := c.localBudget_bounded P (buffer P)
  exact int_power a.extra_measurable a.extra_nonneg (fun _ => hM _ _) _

theorem extra_integrable : Integrable a.extra (inputs c.Λ) := by
  simpa only [pow_one] using a.extra_integrable_power 1

theorem extra_twelfth : ∫ ω, a.extra ω^12 ∂inputs c.Λ ≤ bufferError P T R^12 := by
  let F (i : Index T R) (ω : Inputs) := c.localBudget P (buffer P) (finish T (delta T R i)) ω^12
  have hi (i : Index T R) : Integrable (F i) (inputs c.Λ) := budget_int _ _ _ _ _
  have h (ω : Inputs) : a.extra ω^12 ≤ ∑ i, F i ω := by
    obtain ⟨i,hi⟩ := delta_surj (a.valid ω).1
    have hh (j : Index T R) (_ : j ∈ Finset.univ) : 0 ≤ F j ω := by
      unfold F
      exact pow_nonneg (c.localBudget_nonneg _ _ _ _) _
    have hs := Finset.single_le_sum hh (Finset.mem_univ i)
    simp only [F,hi] at hs
    exact hs
  refine (integral_mono (a.extra_integrable_power 12)
    (integrable_finsetSum _ (f := F) (fun i _ => hi i)) h).trans ?_
  rw [integral_finsetSum _ (f := F) (fun i _ => hi i),bufferError_pow]
  apply (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => budget_twelfth c P (buffer P) _)).trans
  simp only [Finset.card_univ,Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [mul_right_comm (2*(R:ℝ)+1)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [Nat.cast_nonneg (α := ℝ) R,Nat.cast_nonneg (α := ℝ) T]

theorem extra_second : ∫ ω, a.extra ω^2 ∂inputs c.Λ ≤ bufferError P T R^2 := by
  have hi := a.extra_integrable_power 2
  have h := (convexOn_pow (𝕜 := ℝ) 6).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ (fun ω => sq_nonneg (a.extra ω))) hi
    (by simp only [Function.comp_def,← pow_mul]; exact a.extra_integrable_power _)
  simp only [← pow_mul] at h
  apply (pow_le_pow_iff_left₀ (integral_nonneg (fun ω => sq_nonneg _))
    (sq_nonneg _) (by decide : 6 ≠ (0:ℕ))).mp
  rw [← pow_mul]
  exact h.trans a.extra_twelfth

theorem extra_mean : ∫ ω, a.extra ω ∂inputs c.Λ ≤ bufferError P T R := by
  have h := (convexOn_pow (𝕜 := ℝ) 12).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ a.extra_nonneg) a.extra_integrable (a.extra_integrable_power 12)
  exact (pow_le_pow_iff_left₀ (integral_nonneg a.extra_nonneg)
    (bufferError_pos _ _ _).le (by decide : 12 ≠ (0:ℕ))).mp (h.trans a.extra_twelfth)

end Policy

end
end KPZ.Tests
