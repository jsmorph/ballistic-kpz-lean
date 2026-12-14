module

public import KPZ.Entropy.Tensor
public import KPZ.Entropy.Derivative

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real ProbabilityTheory Resample
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {f : (ι → ℝ) → ℝ} {C t : ℝ}

structure SelfBound (f : (ι → ℝ) → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  upper : ∀ x, f x ≤ C
  drop : ∀ i x, f x - f (erase i x) ∈ Set.Icc (0:ℝ) 1
  total : ∀ x, ∑ i, (f x - f (erase i x)) ≤ f x

theorem SelfBound.nonneg (h : SelfBound f C) (x : ι → ℝ) : 0 ≤ f x :=
  le_trans (Finset.sum_nonneg fun i _ => (h.drop i x).1) (h.total x)

theorem SelfBound.weight (h : SelfBound f C) (ht : 0 ≤ t) :
    Weight (fun x => exp (t * f x)) (exp (t*C)) :=
  ⟨(measurable_const.mul h.meas).exp,
    fun x => one_le_exp_iff.mpr (mul_nonneg ht (h.nonneg x)),
    fun x => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.upper x) ht)⟩

theorem secant {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    exp (-(t*d)) - 1 + t*d ≤ (exp (-t) - 1 + t) * d := by
  have hv := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ (0 : ℝ))
    hd.1 (sub_nonneg.mpr hd.2) (show d + (1-d) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one, mul_neg] at hv
  rw [mul_comm d t] at hv
  linarith only [hv]

theorem exp_cost (h : SelfBound f C) (t : ℝ) (i : ι) (x : ι → ℝ) :
    cost (fun y => exp (t * f y)) i x ≤
      (exp (-t) - 1 + t) * (f x - f (erase i x)) * exp (t * f x) := by
  have e : exp (-(t * (f x - f (erase i x)))) * exp (t * f x) =
      exp (t * f (erase i x)) := by
    rw [← exp_add]
    congr 1
    ring
  have ha := mul_le_mul_of_nonneg_right (secant (h.drop i x) t) (exp_pos (t * f x)).le
  rw [add_mul,sub_mul,e] at ha
  simp only [cost,log_exp]
  linarith only [ha]

theorem total_cost (h : SelfBound f C) (t : ℝ) (x : ι → ℝ) :
    ∑ i, cost (fun y => exp (t * f y)) i x ≤
      (exp (-t) - 1 + t) * (f x * exp (t * f x)) := by
  apply (Finset.sum_le_sum fun i _ => exp_cost h t i x).trans
  rw [← Finset.sum_mul,← Finset.mul_sum,← mul_assoc]
  have hp : 0 ≤ exp (-t) - 1 + t := by linarith only [add_one_le_exp (-t)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.total x) hp)
    (exp_pos _).le

variable (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

theorem SelfBound.interior (h : SelfBound f C) (t : ℝ) :
    t ∈ interior (integrableExpSet f (Measure.pi μ)) := by
  have e : integrableExpSet f (Measure.pi μ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro r
    apply Integrable.of_bound ((measurable_const.mul h.meas).exp).aestronglyMeasurable
      (exp (|r| * C))
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact mul_le_mul (le_abs_self r) (h.upper x) (h.nonneg x) (abs_nonneg r)
  rw [e,interior_univ]
  exact Set.mem_univ _

end
end KPZ.Entropy
