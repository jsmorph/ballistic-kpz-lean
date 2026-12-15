module

public import KPZ.Laguerre.Polynomial
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace KPZ.Laguerre

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

theorem adjacent (n : ℕ) (x : ℝ) :
    laguerrePoly 1 (n+1) x - laguerrePoly 1 n x = laguerrePoly 0 (n+1) x := by
  have he : laguerrePolynomial 1 (n+1) - laguerrePolynomial 1 n =
      laguerrePolynomial 0 (n+1) := by
    ext j
    simp only [Polynomial.coeff_sub,coeff_laguerrePolynomial,Nat.add_zero]
    by_cases hj : j ≤ n
    · have hs : j ≤ n+1 := by omega
      simp only [hj,hs,ite_true,show n+1-j = n-j+1 by omega,Nat.choose_succ_succ (n+1)]
      push_cast
      ring
    · by_cases hk : j ≤ n+1
      · obtain rfl : j = n+1 := by omega
        simp
      · simp [hk,hj]
  simpa only [Polynomial.eval_sub,eval_laguerrePolynomial] using
    congrArg (Polynomial.eval x) he

def q : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => p (n+1) x + p n x

@[simp] theorem p_zero (x : ℝ) : p 0 x = 1 := by simp [p]

@[simp] theorem q_zero (x : ℝ) : q 0 x = 1 := rfl

theorem q_succ (n : ℕ) (x : ℝ) : q (n+1) x = p (n+1) x + p n x := rfl

theorem deriv_q_succ (n : ℕ) (x : ℝ) : HasDerivAt (q (n+1)) (p n x) x := by
  have h := ((hasDerivAt_laguerrePoly 0 (n+1) x).const_mul ((-1:ℝ)^(n+1))).add
    ((hasDerivAt_laguerrePoly 0 n x).const_mul ((-1:ℝ)^n))
  change HasDerivAt (q (n+1)) _ x at h
  convert h using 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,zero_add,p,pow_succ]
    rw [← adjacent]
    ring

theorem deriv_q (n : ℕ) (x : ℝ) : HasDerivAt (q n) (q n x - p n x) x := by
  cases n with
  | zero =>
    rw [q_zero,p_zero,sub_self]
    exact hasDerivAt_const x 1
  | succ n =>
    rw [q_succ,add_sub_cancel_left]
    exact deriv_q_succ n x

@[fun_prop] theorem continuous_q (n : ℕ) : Continuous (q n) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_q n x).continuousAt

end
end KPZ.Laguerre
