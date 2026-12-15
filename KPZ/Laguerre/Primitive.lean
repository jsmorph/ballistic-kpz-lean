module

public import KPZ.Laguerre.Convolution
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZ.Laguerre

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

def rise (u : ℝ) (i : ℕ) (x : ℝ) :=
  q (i+1) x - exp (x-u) * q i (2*u-x)

def inward (u : ℝ) (i : ℕ) (x : ℝ) :=
  exp (-x) * q i x - exp (-u) * q i (2*u-x)

def outward (u : ℝ) (i : ℕ) (x : ℝ) :=
  exp (-x) * p i x - exp (-u) * p i (2*u-x)

@[fun_prop] theorem continuous_rise (u : ℝ) (i : ℕ) : Continuous (rise u i) := by
  unfold rise
  fun_prop

theorem rise_derivative (x u : ℝ) (i : ℕ) :
    HasDerivAt (rise u i) (exp (x/2) * reflected u i x) x := by
  have h := (deriv_q_succ i x).sub
    (((hasDerivAt_id' x).sub_const u).exp.mul
      ((deriv_q i (2*u-x)).comp x ((hasDerivAt_id' x).const_sub (2*u))))
  rw [reflected,phi_eq,phi_eq,mul_sub,← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    show x/2 + -x/2 = 0 by ring,show x/2 + -(2*u-x)/2 = x-u by ring,exp_zero,one_mul]
  convert h using 1
  · rfl
  simp only [Function.comp_apply]
  ring

theorem inward_derivative (x u : ℝ) (i : ℕ) :
    HasDerivAt (inward u i)
      (-(exp (-x) * p i x) + exp (-u) * (q i (2*u-x) - p i (2*u-x))) x := by
  have h := ((hasDerivAt_id' x).neg.exp.mul (deriv_q i x)).sub
    (((deriv_q i (2*u-x)).comp x ((hasDerivAt_id' x).const_sub (2*u))).const_mul
      (exp (-u)))
  convert h using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

theorem pair_derivative (x u : ℝ) (i : ℕ) :
    HasDerivAt (fun t => inward u (i+1) t + inward u i t)
      (-(exp (-x) * rise u i x)) x := by
  convert (inward_derivative x u (i+1)).add (inward_derivative x u i) using 1
  simp only [rise,q_succ,mul_sub,← mul_assoc,← exp_add,show -x+(x-u) = -u by ring]
  ring

theorem inward_succ (x u : ℝ) (i : ℕ) :
    inward u (i+1) x = outward u (i+1) x + outward u i x := by
  simp only [inward,outward,q_succ]
  ring

theorem inward_zero (x u : ℝ) : inward u 0 x = outward u 0 x := by
  simp [inward,outward]

theorem outward_eq (x u : ℝ) (i : ℕ) :
    exp (x/2) * outward u i x = reflected u i x := by
  rw [outward,reflected,phi_eq,phi_eq,mul_sub,← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    show x/2 + -x = -x/2 by ring,show x/2 + -u = -(2*u-x)/2 by ring]

theorem inward_end (u : ℝ) (i : ℕ) : inward u i u = 0 := by
  simp [inward,show 2*u-u = u by ring]

end
end KPZ.Laguerre
