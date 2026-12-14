module

public import KPZ.Entropy.Deletion

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real ProbabilityTheory
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (μ : ι → Measure ℝ)
  [∀ i, IsProbabilityMeasure (μ i)] {f : (ι → ℝ) → ℝ} {C t : ℝ}

theorem SelfBound.integrated (h : SelfBound f C) (ht : 0 < t) :
    (1 - exp (-t)) * (∫ x, f x * exp (t * f x) ∂Measure.pi μ) ≤
      cgf f (Measure.pi μ) t * mgf f (Measure.pi μ) t := by
  have hw := h.weight ht.le
  have hi : MemLp f 2 (Measure.pi μ) := MemLp.of_bound h.meas.aestronglyMeasurable C
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)]
      exact h.upper x)
  have he : Integrable (fun x => f x * exp (t * f x)) (Measure.pi μ) :=
    hi.integrable_mul (hw.two _)
  have hv := (tensor μ hw).trans (integral_mono
    (integrable_finsetSum Finset.univ (fun i _ => cost_int μ hw i))
    (he.const_mul (exp (-t) - 1 + t)) (total_cost h t))
  have e (x) : exp (t * f x) * log (exp (t * f x)) = t * (f x * exp (t * f x)) := by
    rw [log_exp,mul_comm, mul_assoc]
  simp only [e,integral_const_mul] at hv
  unfold cgf mgf
  linarith only [hv]

theorem SelfBound.derivative (h : SelfBound f C) (ht : 0 < t) :
    (1 - exp (-t)) * deriv (cgf f (Measure.pi μ)) t ≤ cgf f (Measure.pi μ) t := by
  rw [deriv_cgf (h.interior μ t),← mul_div_assoc]
  exact (div_le_iff₀ (mgf_pos ((h.weight ht.le).int _))).mpr (h.integrated μ ht)

theorem SelfBound.cumulant (h : SelfBound f C) (ht : 0 < t) :
    cgf f (Measure.pi μ) t ≤ (exp t - 1) * ∫ x, f x ∂Measure.pi μ := by
  have hd : Differentiable ℝ (cgf f (Measure.pi μ)) :=
    fun s => (analyticAt_cgf (h.interior μ s)).differentiableAt
  have hv := exp_ratio_bound cgf_zero hd (fun _ hs => h.derivative μ hs) ht
  simpa only [deriv_cgf_zero (h.interior μ 0),probReal_univ,div_one] using hv

end
end KPZ.Entropy
