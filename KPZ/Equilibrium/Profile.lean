module

public import KPZ.Mean

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

abbrev Profile := ℤ → ℤ

def gradient (h : Profile) (i : ℤ) := h i - h (i-1)

def pin (y : Profile) (i : ℤ) : ℤ :=
  if 0 ≤ i then ∑ k ∈ Finset.range i.toNat, y (k+1)
  else -∑ k ∈ Finset.range (-i).toNat, y (-k)

@[simp] theorem pin_zero (y : Profile) : pin y 0 = 0 := by simp [pin]

theorem pin_nat (y : Profile) (n : ℕ) :
    pin y n = ∑ k ∈ Finset.range n, y (k+1) := by simp [pin]

theorem pin_neg (y : Profile) (n : ℕ) :
    pin y (-n) = -∑ k ∈ Finset.range n, y (-k) := by
  cases n with
  | zero => simp
  | succ n => rw [pin,ite_eq_right (by omega),neg_neg,Int.toNat_natCast]

theorem pin_succ (y : Profile) (i : ℤ) : pin y (i+1) = pin y i + y (i+1) := by
  induction i using Int.negInduction with
  | nat n =>
    rw [← Int.natCast_succ,pin_nat,pin_nat,Finset.sum_range_succ]
    simp
  | neg _ n =>
    cases n with
    | zero => simp [pin]
    | succ n =>
      rw [show -(↑(n+1) : ℤ) + 1 = -n by omega,pin_neg,pin_neg,Finset.sum_range_succ]
      omega

@[simp] theorem gradient_pin (y : Profile) : gradient (pin y) = y := by
  funext i
  have h := pin_succ y (i-1)
  rw [sub_add_cancel] at h
  unfold gradient
  omega

theorem pin_gradient (h : Profile) : pin (gradient h) = fun i => h i - h 0 := by
  funext i
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [pin_succ,ih,gradient,add_sub_cancel_right]
    omega
  | pred n ih =>
    have hp := pin_succ (gradient h) (-n-1)
    rw [sub_add_cancel,ih,gradient] at hp
    omega

@[fun_prop] theorem continuous_gradient : Continuous gradient :=
  continuous_pi fun i => (continuous_apply i).sub (continuous_apply (i-1))

@[fun_prop] theorem continuous_pin : Continuous pin := by
  apply continuous_pi
  intro i
  unfold pin
  by_cases h : 0 ≤ i <;> simp only [h,ite_true,ite_false] <;> fun_prop

def prospective (h : Profile) (i : ℤ) := max (max (h (i-1)) (h i + 1)) (h (i+1))

def transpose (h : Profile) (i j : ℤ) :=
  if i = j then h j + 1 else if |i-j| = 1 then max (h j) (h i) else h j

theorem prospective_update (h : Profile) (i : ℤ) :
    prospective (deposit 1 h i) = transpose (prospective h) i := by
  funext j
  unfold prospective deposit transpose
  by_cases e : i = j
  · subst j
    simp
    omega
  by_cases el : i = j-1
  · subst i
    simp
    omega
  by_cases er : i = j+1
  · subst i
    simp
    omega
  simp only [ite_eq_right e,ite_eq_right el,ite_eq_right er,ite_eq_right (show |i-j| ≠ 1 by rw [Ne,abs_eq (by norm_num)]; omega)]

end
end KPZ.Equilibrium
