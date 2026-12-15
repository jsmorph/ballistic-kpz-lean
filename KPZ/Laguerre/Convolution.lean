module

public import KPZ.Laguerre.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace KPZ.Laguerre

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

theorem p_at_zero (i : ℕ) : p i 0 = (-1:ℝ)^i := by
  unfold p
  rw [laguerrePoly_def,Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

@[simp] theorem q_succ_zero (i : ℕ) : q (i+1) 0 = 0 := by
  rw [q_succ,p_at_zero,p_at_zero,pow_succ]
  ring

theorem convolution_step (t : ℝ) (i j : ℕ) :
    (∫ x in (0:ℝ)..t, p i x * p (j+1) (t-x)) = ∫ x in (0:ℝ)..t, p (i+1) x * p j (t-x) := by
  have hc (k l : ℕ) : IntervalIntegrable (fun x => p k x * p l (t-x)) volume 0 t :=
    (show Continuous (fun x => p k x * p l (t-x)) by fun_prop).intervalIntegrable _ _
  have h (x : ℝ) : HasDerivAt (fun y => q (i+1) y * q (j+1) (t-y))
      (p i x * p (j+1) (t-x) - p (i+1) x * p j (t-x)) x := by
    convert (deriv_q_succ i x).mul ((deriv_q_succ j (t-x)).comp x
      ((hasDerivAt_id' x).const_sub t)) using 1
    · rfl
    simp only [Function.comp_apply,q_succ]
    ring
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (hc _ _) (hc _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      ((hc _ _).sub (hc _ _))]
  simp

theorem convolution_p (t : ℝ) (i j : ℕ) :
    (∫ x in (0:ℝ)..t, p i x * p j (t-x)) = q (i+j+1) t := by
  induction j generalizing i with
  | zero =>
    simp only [p_zero,mul_one,Nat.add_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_q_succ i x)
      ((continuous_p i).intervalIntegrable _ _),q_succ_zero,sub_zero]
  | succ j ih => rw [convolution_step,ih,show i+1+j = i+j.succ by omega]

theorem convolution (hu : 0 ≤ u) (i j : ℕ) :
    (∫ x in Icc 0 (2*u), phi i x * phi j (2*u-x)) =
      phi (i+j) (2*u) + phi (i+j+1) (2*u) := by
  have h (x : ℝ) : phi i x * phi j (2*u-x) =
      exp (-(2*u)/2) * (p i x * p j (2*u-x)) := by
    rw [phi_eq,phi_eq,mul_mul_mul_comm,← Real.exp_add]
    congr 2
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*u)]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,convolution_p,q_succ,phi_eq,phi_eq]
  ring

end
end KPZ.Laguerre
