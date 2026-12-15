module

public import KPZ.Laguerre.Basic

@[expose] public section

namespace KPZ.Laguerre

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

theorem phi_eq (i : ℕ) (x : ℝ) : phi i x = exp (-x/2) * p i x := by
  simp only [phi,p,laguerrePhi_def,Nat.add_zero,Nat.cast_zero,zero_div,rpow_zero,
    div_self (by positivity : (i.factorial:ℝ) ≠ 0),sqrt_one]
  ring

@[fun_prop] theorem continuous_p (i : ℕ) : Continuous (p i) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_laguerrePoly 0 i x).continuousAt)

@[fun_prop] theorem continuous_phi (i : ℕ) : Continuous (phi i) := by
  simp_rw [funext (phi_eq i)]
  fun_prop

@[fun_prop] theorem continuous_reflected (u : ℝ) (i : ℕ) :
    Continuous (reflected u i) :=
  (continuous_phi i).sub ((continuous_phi i).comp (continuous_const.sub continuous_id))

end
end KPZ.Laguerre
