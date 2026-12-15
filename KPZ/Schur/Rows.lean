module

public import KPZ.Schur.Difference
public import KPZ.Triangle.Rows
public import KPZ.Laguerre.Primitive

@[expose] public section

namespace KPZ.Schur

open MeasureTheory Real Matrix Set Triangle
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

open Laguerre

def middle (u : ℝ) (i : Fin (m+1)) : ℝ → ℝ :=
  Fin.cases (fun _ => 1) (fun j => rise u j.val) i

def lastRow (u : ℝ) (i : Fin (m+1)) : ℝ → ℝ :=
  Fin.cases (inward u 0) (fun j x => inward u (j.val+1) x + inward u j.val x) i

@[fun_prop] theorem continuous_middle (u : ℝ) (i : Fin (m+1)) : Continuous (middle u i) := by
  induction i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_rise u i.val

theorem middle_zero (u : ℝ) (x : ℝ) : middle u (0 : Fin (m+1)) x = 1 := rfl

theorem middle_succ (u : ℝ) (i : Fin m) (x : ℝ) : middle u i.succ x = rise u i.val x := rfl

theorem lastRow_end (u : ℝ) (i : Fin (m+1)) : lastRow u i u = 0 := by
  induction i using Fin.cases <;> simp [lastRow,inward_end]

theorem lastRow_derivative (u x : ℝ) (i : Fin (m+1)) :
    HasDerivAt (lastRow u i) (-(exp (-x)*middle u i x)) x := by
  induction i using Fin.cases with
  | zero =>
    simpa [lastRow,middle_zero] using inward_derivative x u 0
  | succ i => exact pair_derivative x u i.val

theorem rise_interval {a b : ℝ} (hab : a ≤ b) (u : ℝ) (i : ℕ) :
    (∫ t in Icc a b, exp (t/2) * reflected u i t) = rise u i b - rise u i a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => rise_derivative t u i)
    ((show Continuous (fun t => exp (t/2) * reflected u i t) by fun_prop).intervalIntegrable _ _)

theorem last_interval {a b : ℝ} (hab : a ≤ b) (u : ℝ) (i : Fin (m+1)) :
    (∫ t in Icc a b, exp (-t) * middle u i t) = lastRow u i a - lastRow u i b := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  have hd (t : ℝ) : HasDerivAt (fun v => -lastRow u i v) (exp (-t)*middle u i t) t := by
    have h := (lastRow_derivative u t i).neg
    rw [neg_neg] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t => exp (-t) * middle u i t) by fun_prop).intervalIntegrable _ _)]
  ring

end
end KPZ.Schur
