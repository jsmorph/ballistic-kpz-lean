module

public import KPZ.Response.WeakCovariance
public import KPZ.Response.GaussianNorm

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

private theorem symmetric_exp (x : ℝ) :
    |exp x + exp (-x) - 2 - x^2| ≤ 3 * |x|^3 * exp |x| := by
  have he := one_le_exp (abs_nonneg x)
  have hu := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3 * |x|^3)
  rw [mul_one] at hu
  rcases le_total |x| 1 with hx|hx
  · have h := Real.exp_bound hx (by decide : 0 < 3)
    have h' := Real.exp_bound ((abs_neg x).le.trans hx) (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ,Nat.factorial,abs_neg] at h h'
    rw [abs_le] at h h' ⊢
    constructor <;> linarith [pow_nonneg (abs_nonneg x) 3]
  have hs : x^2 ≤ |x|^3 := by
    rw [← sq_abs]
    exact pow_le_pow_right₀ hx (by decide)
  have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ hx (n := 3)) (exp_pos |x|).le
  rw [abs_le]
  constructor
  · linarith [one_le_pow₀ hx (n := 3),exp_pos x,exp_pos (-x)]
  · linarith [exp_le_exp.mpr (le_abs_self x), exp_le_exp.mpr (neg_le_abs x),
      sq_nonneg x, exp_pos |x|]

def expMajorant (x : ℝ) := 18 * exp (2*|x|)

private theorem symmetric_exp_scaled {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (x : ℝ) :
    |exp (s*x) + exp (-s*x) - 2 - s^2*x^2| ≤ s^3 * expMajorant x := by
  have h : |x|^3 ≤ 6 * exp |x| := by
    have hp := pow_div_factorial_le_exp |x| (abs_nonneg x) 3
    norm_num [Nat.factorial] at hp
    linarith
  rw [neg_mul,← mul_pow]
  apply (symmetric_exp _).trans
  rw [abs_mul,abs_of_nonneg hs,mul_pow,expMajorant,two_mul,exp_add]
  calc
    _ ≤ 3 * (s^3 * (6 * exp |x|)) * exp |x| := by
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) hs'
    _ = _ := by ring

theorem memLp_exp_gaussian (V : ℝ≥0) (s : ℝ) :
    MemLp (fun x => exp (s*x)) 2 (gaussianReal 0 V) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  simp_rw [← exp_nat_mul]
  simpa only [Nat.cast_ofNat,mul_assoc] using
    (integrable_exp_mul_gaussianReal (μ := 0) (v := V) (2*s))

theorem memLp_expMajorant (V : ℝ≥0) :
    MemLp expMajorant 2 (gaussianReal 0 V) := by
  have he := ((memLp_exp_gaussian V 2).add (memLp_exp_gaussian V (-2))).const_mul 18
  apply he.mono (by unfold expMajorant; fun_prop)
  filter_upwards with x
  simp only [Real.norm_eq_abs,expMajorant,Pi.add_apply]
  rw [abs_of_pos (by positivity)]
  refine le_trans ?_ (le_abs_self _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [exp_pos (-2*x)]
  · rw [abs_of_nonpos hx,mul_neg,← neg_mul]
    linarith [exp_pos (2*x)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {J Z : Ω → ℝ} {V : ℝ≥0} {s : ℝ}

private def expError (s : ℝ) (x : ℝ) := exp (s*x) + exp (-s*x) - 2 - s^2*x^2

omit [IsProbabilityMeasure μ] in
private theorem expError_norm (hZ : MeasurePreserving Z μ (gaussianReal 0 V))
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    NormBound μ (expError s ∘ Z) 2 (s^3 * lpNorm expMajorant 2 (gaussianReal 0 V)) := by
  have h : NormBound (gaussianReal 0 V) expMajorant 2 (lpNorm expMajorant 2 (gaussianReal 0 V)) :=
    ⟨memLp_expMajorant V,le_rfl⟩
  apply ((h.const_mul (pow_nonneg hs 3)).comp hZ).mono_ae
  · unfold expError
    have := hZ.measurable
    fun_prop
  filter_upwards with x
  exact (symmetric_exp_scaled hs hs' (Z x)).trans (le_abs_self _)

def tiltedMean (μ : Measure Ω) (J Z : Ω → ℝ) (s : ℝ) :=
  ∫ x, J x * exp (s * Z x) ∂μ

/-- Symmetric Gaussian tilts recover the covariance to third order, uniformly
over the coupling of the observable with the normal variable. -/
theorem tiltedMean_error (hJ : MemLp J 2 μ) (hm : (∫ x, J x ∂μ) = 0)
    (hZ : MeasurePreserving Z μ (gaussianReal 0 V)) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    |tiltedMean μ J Z s + tiltedMean μ J Z (-s) - s^2 * covariance J (Z^2) μ| ≤
      lpNorm J 2 μ * (s^3 * lpNorm expMajorant 2 (gaussianReal 0 V)) := by
  have h : NormBound μ J 2 (lpNorm J 2 μ) := ⟨hJ,le_rfl⟩
  have hsq := (normalNorm_bound hZ (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).sq.finite
  have hi (u : ℝ) : Integrable (fun x => J x * exp (u * Z x)) μ :=
    hJ.integrable_mul ((memLp_exp_gaussian V u).comp_measurePreserving hZ)
  have h₂ := (hJ.integrable (by norm_num)).mul_const 2
  have h₃ := (hJ.integrable_mul hsq).const_mul (s^2)
  have he : J * (expError s ∘ Z) = (fun x => J x * exp (s * Z x)) +
      (fun x => J x * exp (-s * Z x)) - (fun x => J x * 2) -
      (fun x => s^2 * (J * Z^2) x) := by
    funext x
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Function.comp_apply,expError]
    ring
  have hb := (h.mul (expError_norm hZ hs hs')).mean le_rfl
  rw [he,integral_sub' (((hi s).add (hi (-s))).sub h₂) h₃,
    integral_sub' ((hi s).add (hi (-s))) h₂,integral_add' (hi s) (hi (-s)),
    integral_mul_const,hm,integral_const_mul,zero_mul,sub_zero] at hb
  rw [covariance_eq_sub hJ hsq,hm,zero_mul,sub_zero]
  exact hb

end Response

end
end KPZ
