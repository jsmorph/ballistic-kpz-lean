module

public import KPZ.Jump.Gap.Taylor

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

abbrev standard : Measure ℝ := gaussianReal 0 1

theorem integrable_weight (x : ℝ) : Integrable (weight x) standard := by
  unfold weight
  simp only [sub_eq_add_neg,exp_add]
  exact (integrable_exp_mul_gaussianReal x).mul_const _

theorem shift_integral {ψ : ℝ → ℝ} (hψ : Measurable ψ) (x : ℝ) :
    (∫ v, ψ (v+x) ∂standard) = ∫ v, weight x v * ψ v ∂standard := by
  have h := Response.tiltedMean_shift zero_lt_one (measurable_const (a := ()))
    (MeasurePreserving.id standard) (indepFun_const_left _ _)
    (hψ.comp measurable_snd) x
  simp only [Response.tiltedMean,id_eq,Function.comp_apply,NNReal.coe_one,one_mul] at h
  apply mul_left_cancel₀ (exp_pos (x^2/2)).ne'
  rw [← h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [weight,← mul_assoc,← exp_add,add_sub_cancel,mul_comm]

theorem weight_one (x : ℝ) : (∫ v, weight x v ∂standard) = 1 := by
  simpa using (shift_integral (measurable_const (a := (1:ℝ))) x).symm

theorem integral_exp_absolute (c : ℝ) : Integrable (fun v => exp (c*|v|+1)) standard := by
  have h := ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).add
    (integrable_exp_mul_gaussianReal (-c))).mul_const (exp 1)
  apply h.mono' (by fun_prop)
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv];exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hv,mul_neg,← neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem integrable_envelope (k : ℕ) : Integrable (envelope k) standard :=
  (integral_exp_absolute _).const_mul _

def coefficient (i j : ℕ) (v : ℝ) := (v^i / i.factorial)*((-(1:ℝ)/2)^j / j.factorial)

theorem coefficient_bound (i j : ℕ) (v : ℝ) :
    |coefficient i j v| ≤ exp (1*|v|+1) := by
  rw [coefficient,abs_mul,abs_div,abs_div,abs_pow,abs_pow,Nat.abs_cast,Nat.abs_cast,
    exp_add,one_mul]
  exact mul_le_mul (pow_div_factorial_le_exp _ (abs_nonneg _) i)
    ((pow_div_factorial_le_exp _ (abs_nonneg _) j).trans (exp_le_exp.mpr (by norm_num)))
    (by positivity) (exp_pos _).le

theorem integrable_coefficient (i j : ℕ) : Integrable (coefficient i j) standard := by
  apply (integral_exp_absolute 1).mono' (by unfold coefficient;fun_prop)
  filter_upwards with v
  exact coefficient_bound _ _ v

theorem expansion (k : ℕ) (x v : ℝ) : approximation k x v =
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, x^(i+2*j) * coefficient i j v := by
  rw [approximation,series,series,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient,pow_add,pow_mul,mul_pow,show -(x^2)/2 = x^2*(-1/2) by ring,mul_pow]
  ring

def gaussianError (k : ℕ) := 1 + ∫ v, envelope k v ∂standard

theorem gaussianError_pos (k : ℕ) : 0 < gaussianError k :=
  add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg (envelope_nonneg k))

theorem integral_error (k : ℕ) (x : ℝ) {ψ : ℝ → ℝ} (hψ : Test 1 ψ) :
    |(∫ v, ψ (v+x) ∂standard) -
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        x^(i+2*j) * ∫ v, coefficient i j v * ψ v ∂standard)| ≤
      gaussianError k * (|x|^k + |x|^(3*k)) := by
  have hi (i j : ℕ) : Integrable (fun v => coefficient i j v * ψ v) standard := by
    apply (integrable_coefficient i j).mono (by
      exact (by unfold coefficient; have := hψ.measurable; fun_prop : Measurable
        (fun v => coefficient i j v * ψ v)).aestronglyMeasurable)
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hψ.bound _)
  have ht (i j : ℕ) := (hi i j).const_mul (x^(i+2*j))
  have he : Integrable (fun v => weight x v * ψ v) standard := by
    apply (integrable_weight x).mono (by unfold weight;have := hψ.measurable;fun_prop)
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hψ.bound _)
  have hT (i : ℕ) := integrable_finsetSum (Finset.range k) (fun j _ => ht i j)
  have hE := integrable_finsetSum (Finset.range k) (fun i _ => hT i)
  rw [shift_integral hψ.measurable]
  simp_rw [← integral_const_mul]
  simp_rw [← integral_finsetSum (Finset.range k) (fun j _ => ht _ j),
    ← integral_finsetSum (Finset.range k) (fun i _ => hT i)]
  rw [← integral_sub he hE,← Real.norm_eq_abs]
  have hw := (integrable_weight x).const_mul (|x|^k)
  have hv := (integrable_envelope k).const_mul (|x|^k+|x|^(3*k))
  refine (norm_integral_le_of_norm_le (hw.add hv) ?_).trans ?_
  · filter_upwards with v
    simp only [Real.norm_eq_abs,← mul_assoc,← Finset.sum_mul,← expansion,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hψ.bound _)).trans (approximation_error k x v)
  simp only [Pi.add_apply]
  rw [integral_add hw hv,integral_const_mul,integral_const_mul,weight_one,gaussianError]
  linarith [show 0 ≤ |x|^(3*k) by positivity]

end
end KPZ.Jump
