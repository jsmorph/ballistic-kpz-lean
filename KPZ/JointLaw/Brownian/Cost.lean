module

public import KPZ.JointLaw.Brownian.Scales

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

namespace Right

variable {R : ℝ}

theorem size_step (ha : 0 < a) (hR : 2 ≤ R) (z : ℝ) (j : ℕ) (f : Line) :
    size a R z (j+1) f ≤ size a R z j f / 2 + |increment a R z j f| := by
  have h₀ := scale_pos ha hR j
  have h₁ := scale_pos ha hR (j+1)
  have h₂ := clock_width ha hR j
  have h₃ : 0 < √(clock a R (j+1)-clock a R j) := by linarith
  unfold size increment
  rw [abs_mul,abs_inv,abs_of_pos h₃,inv_mul_eq_div,div_div]
  calc
    _ ≤ (|Drift.gap z (z+clock a R j) f| +
        |Drift.gap (z+clock a R j) (z+clock a R (j+1)) f|) / scale a R (j+1) := by
      apply div_le_div_of_nonneg_right _ h₁.le
      unfold Drift.gap
      rw [← sub_add_sub_cancel (f _) (f (z+clock a R j)) (f z),add_comm]
      exact abs_add_le _ _
    _ ≤ _ := by
      rw [add_div]
      gcongr
      · linarith [scale_double ha hR j]
      exact h₂.2

theorem sum_size (ha : 0 < a) (hR : 2 ≤ R) (z : ℝ) (n : ℕ) (f : Line) :
    (∑ i : Fin n, size a R z i.val f) ≤ 2 * cost a R z n f ∧
      (∑ i : Fin n, size a R z (i.val+1) f) ≤ 2 * cost a R z n f := by
  have h₀ : size a R z 0 f = 0 := by simp [size,Drift.gap,clock,scale]
  have h₁ : 0 ≤ size a R z n f := div_nonneg (abs_nonneg _) (scale_pos ha hR n).le
  have h₂ := (Fin.sum_univ_castSucc (fun i : Fin (n+1) => size a R z i.val f)).symm.trans
    (Fin.sum_univ_succ _)
  simp only [Fin.val_zero,Fin.val_last,Fin.val_castSucc,Fin.val_succ,h₀,zero_add] at h₂
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    size_step ha hR z i.val f
  rw [Finset.sum_add_distrib,← Finset.sum_div] at h₃
  unfold cost
  constructor <;> linarith

private theorem gaussian_cost :
    0 < (∫ x, exp |x| ∂gaussianReal 0 2) ∧ (∫ x, exp |x| ∂gaussianReal 0 2) ≤ exp 2 := by
  let μ := gaussianReal 0 2
  have he (t : ℝ) : (∫ x, exp (t*x) ∂μ) = exp (t^2) := by
    simpa [mgf,μ] using mgf_gaussianReal (μ := 0) (v := 2) HasLaw.id t
  have hh := (integrable_exp_mul_gaussianReal (μ:=0) (v:=2) 1).add
    (integrable_exp_mul_gaussianReal (-1))
  have hl : (fun x : ℝ => exp |x|) ≤ (fun x => exp (1*x)) + (fun x => exp (-1*x)) := by
    intro x
    rcases le_total 0 x with hx|hx
    · simp only [Pi.add_apply,one_mul,abs_of_nonneg hx]
      exact le_add_of_nonneg_right (exp_pos _).le
    simp only [Pi.add_apply,neg_one_mul,abs_of_nonpos hx]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hu := hh.mono' (f:=fun x => exp |x|) (by fun_prop)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact hl x)
  constructor
  · have hc := integral_mono (integrable_const (μ:=μ) 1) hu
      (fun x => Real.one_le_exp (abs_nonneg x))
    simpa [μ] using (lt_of_lt_of_le (show (0:ℝ) < ∫ _x, (1:ℝ) ∂μ by simp) hc)
  apply (integral_mono hu hh hl).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)),
    he, he]
  norm_num
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem cost_tail (h : Brownian.Law σ 2) (ha : 0 < a) (hR : 2 ≤ R) (z : ℝ) (n : ℕ) :
    (σ : Measure Line).real {f | 8*n < cost a R z n f} ≤ exp (-6*n) := by
  let Y (i : Fin n) := (fun x : ℝ => exp |x|) ∘ increment a R z i.val
  have hi : iIndepFun Y (σ : Measure Line) :=
    (increments_indep h ha hR z n).comp _ (fun i => by fun_prop)
  have hm (i : Fin n) : Measurable (Y i) := by unfold Y;fun_prop
  let F := fun f : Line => exp (cost a R z n f)
  have hF : (∫ f, F f ∂(σ : Measure Line)) = (∫ x, exp |x| ∂gaussianReal 0 2)^n := by
    have he : F = fun f => ∏ i : Fin n, Y i f := by
      funext f
      unfold F cost
      rw [Real.exp_sum];rfl
    have hY (i : Fin n) : (∫ f, Y i f ∂(σ : Measure Line)) = ∫ x, exp |x| ∂gaussianReal 0 2 :=
      (increment_law h ha hR z i.val).hasLaw.integral_comp (f:=fun x => exp |x|) (by fun_prop)
    rw [he,hi.integral_fun_prod_eq_prod_integral (fun i => (hm i).aestronglyMeasurable)]
    simp only [hY,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hI : Integrable F (σ : Measure Line) := by
    by_contra hh
    rw [integral_undef hh] at hF
    exact (pow_pos gaussian_cost.1 n).ne hF
  have he := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun f => (exp_pos _).le)
    hI (exp (8*n))
  rw [hF] at he
  apply le_trans (measureReal_mono (μ:=(σ : Measure Line)) (s₂:={f | exp (8*n) ≤ F f})
    (fun f hf => Real.exp_le_exp.mpr (le_of_lt hf)))
  apply le_of_mul_le_mul_left _ (exp_pos (8*n))
  apply he.trans
  rw [← Real.exp_add,show (8:ℝ)*n + -6*n = n*2 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ gaussian_cost.1.le gaussian_cost.2 _

end Right

end
end KPZ.JointLaw.Branch
