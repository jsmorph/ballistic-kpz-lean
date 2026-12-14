module

public import KPZ.Penalty.Charge

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem point_connected {R : Point → Point → Prop} (hr : Equivalence R)
    (h : ∀ a d, R a (advance a d)) (a b : Point) : R a b := by
  have hor (j x : ℤ) (d : Move) : R (j,x) (j,d.dest x) :=
    hr.trans (h (j,x) d) (hr.symm (h (j,d.dest x) .stay))
  have vert (j : ℤ) : R 0 (j,0) := by
    induction j using Int.induction_on with
    | zero => exact hr.refl _
    | succ i ih => exact hr.trans ih (h (_,_) .stay)
    | pred i ih =>
      apply hr.trans ih
      apply hr.symm
      simpa only [advance,Move.dest,sub_add_cancel] using h (-(i:ℤ)-1,0) .stay
  have h₀ (p : Point) : R 0 p := by
    rcases p with ⟨j,x⟩
    induction x using Int.induction_on with
    | zero => exact vert j
    | succ i ih => exact hr.trans ih (hor _ _ .right)
    | pred i ih => exact hr.trans ih (hor _ _ .left)
  exact hr.trans (hr.symm (h₀ a)) (h₀ b)

def average (Λ n : ℕ) (a : Point) (z : Environment) :=
  (∑ i ∈ Finset.range (n+1), freeCharge Λ (i+1) a z) / (↑(n+1):ℝ)

def difference (Λ : ℕ) (a b : Point) (n : ℕ) (z : Environment) :=
  average Λ n a z - average Λ n b z

theorem average_translate (Λ n : ℕ) (a b : Point) (z : Environment) :
    average Λ n a (translate b z) = average Λ n (a+b) z := by
  simp only [average,freeCharge_translate]

theorem average_reflect (Λ n : ℕ) (a : Point) (z : Environment) :
    average Λ n a (reflect z) = average Λ n (mirror a) z := by
  simp only [average,freeCharge_reflect]

@[fun_prop] theorem measurable_average (Λ n : ℕ) (a : Point) : Measurable (average Λ n a) :=
  (Finset.measurable_sum _ (fun _ _ => measurable_freeCharge _ _ _)).div_const _

theorem integrable_average (Λ n : ℕ) (a : Point) : Integrable (average Λ n a) (world Λ) :=
  (integrable_finsetSum _ (fun _ _ => integrable_freeCharge _ _ _)).div_const _

theorem integral_average (Λ n : ℕ) (a : Point) :
    (∫ z, average Λ n a z ∂world Λ) = ∫ z, average Λ n 0 z ∂world Λ := by
  simpa only [average_translate,zero_add] using
    integral_preserving (translate_law Λ a) (measurable_average Λ n 0)

theorem integral_difference (Λ : ℕ) (a b : Point) (n : ℕ) :
    (∫ z, difference Λ a b n z ∂world Λ) = 0 := by
  unfold difference
  rw [integral_sub (integrable_average _ _ _) (integrable_average _ _ _),
    integral_average Λ _ a,integral_average Λ _ b,sub_self]

theorem difference_step (Λ : ℕ) (a : Point) (d : Move) (n : ℕ) (z : Environment) :
    difference Λ a (advance a d) n z ≤ cost Λ a d z - endError Λ (advance a d) n z := by
  have hs := Finset.sum_le_sum (s := Finset.range (n+1))
    (fun i _ => freeCharge_extend Λ i a d z)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have he := Finset.sum_range_succ' (fun i => freeCharge Λ i (advance a d) z) (n+1)
  rw [Finset.sum_range_succ,freeCharge_zero,add_zero] at he
  have hn : 0 < (↑(n+1):ℝ) := by positivity
  rw [difference,average,average,endError,← sub_div,div_le_iff₀ hn,sub_mul,
    div_mul_cancel₀ _ hn.ne']
  linarith

theorem difference_upper (Λ : ℕ) (a : Point) (d : Move) (n : ℕ) (z : Environment) :
    difference Λ a (advance a d) n z ≤ 2*(|v Λ * (tau Λ:ℝ)|+1) + Λ := by
  apply (difference_step _ _ _ _ _).trans
  linarith [(abs_le.mp (cost_abs Λ a d z)).2,
    (abs_le.mp (endError_abs Λ (advance a d) n z)).1]

theorem difference_step_bounded (Λ : ℕ) (a : Point) (d : Move) :
    Weak.Bounded (world Λ) (difference Λ a (advance a d)) := by
  let b := advance a d
  let C := 2*(|v Λ * (tau Λ:ℝ)|+1) + Λ
  have hi (n : ℕ) : Integrable (difference Λ a b n) (world Λ) :=
    (integrable_average _ _ _).sub (integrable_average _ _ _)
  refine ⟨fun _ => (measurable_average _ _ _).sub (measurable_average _ _ _),hi,2*C,?_⟩
  intro n
  have hup (z : Environment) : |difference Λ a b n z| ≤ 2*C - difference Λ a b n z := by
    have h : difference Λ a b n z ≤ C := difference_upper _ _ _ _ _
    have hc : 0 ≤ C := by unfold C; positivity
    rw [abs_le]
    constructor <;> linarith
  apply (integral_mono (hi n).abs ((integrable_const _).sub (hi n)) hup).trans
  simp only [Pi.sub_apply,integral_sub (integrable_const _) (hi n),integral_difference]
  simp

theorem difference_bounded (Λ : ℕ) (a b : Point) :
    Weak.Bounded (world Λ) (difference Λ a b) := by
  apply point_connected (R := fun a b => Weak.Bounded (world Λ) (difference Λ a b))
    _ (difference_step_bounded Λ)
  constructor
  · intro a
    rw [show difference Λ a a = (fun _ _ => 0) by funext n z; simp [difference]]
    exact Weak.Bounded.const measurable_const (integrable_const _)
  · intro a b h
    simpa only [show difference Λ b a = -difference Λ a b by funext n z; simp [difference]]
      using h.neg
  · intro a b c h g
    rw [show difference Λ a c = difference Λ a b + difference Λ b c by
      funext n z; simp [difference]]
    exact h.add g

end
end KPZ.Penalty
