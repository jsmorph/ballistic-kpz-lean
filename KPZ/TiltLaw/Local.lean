module

public import KPZ.TiltLaw.Ramp

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

open Finset

def nearby (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range n, if j < i then p/n else 0

theorem nearby_bound (hn : 0 < n) (p : ℝ) (j : ℕ) : |nearby n p j| ≤ |p| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ range n, |p/(n:ℝ)|)
  · apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · simp
  rw [sum_const,card_range,nsmul_eq_mul,slope hn]

theorem radius_step (n : ℕ) {i j : ℕ} (h : i < j) :
    radius n i + n ≤ radius n j := by
  have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  unfold radius
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem one_segment (n : ℕ) (p : ℝ) (i j : ℕ)
    (hy : |y| = radius n j) (hx : |x-y| ≤ n) :
    |(Drift.segment (-radius n i) (radius n i) (p/n) x -
       Drift.segment (-radius n i) (radius n i) (p/n) y) -
       (if j < i then p/n else 0)*(x-y)| ≤
          if i = j then |p/(n:ℝ)| * |x-y| else 0 := by
  have hr := (Nat.cast_nonneg (α := ℝ) n).trans (radius_ge n i)
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.not_gt,ite_eq_right h.ne,zero_mul,sub_zero]
    have hd := radius_step n h
    rcases le_total 0 y with h₀|h₀
    · rw [abs_of_nonneg h₀] at hy
      rw [segment_right (neg_le_self hr) (show radius n i ≤ x by linarith [(abs_le.mp hx).1]),
        segment_right (neg_le_self hr) (show radius n i ≤ y by linarith),sub_self,abs_zero]
    rw [abs_of_nonpos h₀] at hy
    rw [segment_left (neg_le_self hr) (show x ≤ -radius n i by linarith [(abs_le.mp hx).2]),
      segment_left (neg_le_self hr) (show y ≤ -radius n i by linarith),sub_self,abs_zero]
  · subst i
    rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,zero_mul,sub_zero]
    have he := (segment_lipschitz (-radius n j) (radius n j) (A := |p/(n:ℝ)|.toNNReal)
      (Real.le_coe_toNNReal _)).dist_le_mul x y
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (abs_nonneg _)] using he
  have hd := radius_step n h
  have hy' : |y| ≤ radius n i := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx' : |x| ≤ radius n i := by linarith [abs_sub_abs_le_abs_sub x y, le_abs_self (|x|-|y|)]
  rw [ite_eq_left h,ite_eq_right h.ne',segment_inside (neg_nonpos.mpr hr) hr
    (abs_le.mp hx').1 (abs_le.mp hx').2,segment_inside (neg_nonpos.mpr hr) hr
    (abs_le.mp hy').1 (abs_le.mp hy').2,← mul_sub,sub_self,abs_zero]

theorem ramp_near (hj : j ∈ range n) (p : ℝ) (hy : |y| = radius n j)
    (hx : |x-y| ≤ n) :
    |(ramp n p x - ramp n p y) - nearby n p j*(x-y)| ≤ |p/(n:ℝ)| * |x-y| := by
  rw [ramp_apply,ramp_apply,nearby,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s := range n) (fun i _ => one_segment n p i j hy hx)).trans
    (by rw [sum_ite_eq',ite_eq_left hj])

theorem ramp_compare (hn : 0 < n) (hj : j ∈ range n) (p : ℝ) (hy : |y| = radius n j)
    (hx : |x-y| ≤ r) :
    |(ramp n p x - ramp n p y) - (linearDrift (nearby n p j) x -
      linearDrift (nearby n p j) y)| ≤ |p/(n:ℝ)| * (r+2*r^2) := by
  rw [linearDrift_apply,linearDrift_apply,← mul_sub]
  rcases le_total |x-y| n with h|h
  · exact (ramp_near hj p hy h).trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
  have he := (ramp_lip hn (Real.le_coe_toNNReal |p|)).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (abs_nonneg _)] at he
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have ha := mul_le_mul (nearby_bound hn p j) hx (abs_nonneg _) (abs_nonneg _)
  have hb := he.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  apply (add_le_add hb ha).trans
  rw [← slope hn p]
  have hr := (abs_nonneg _).trans hx
  nlinarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.trans hx) hr) (abs_nonneg (p/(n:ℝ))),
    mul_nonneg (abs_nonneg (p/(n:ℝ))) hr]

end
end KPZ.TiltLaw
