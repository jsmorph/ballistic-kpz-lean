module

public import KPZ.Response.BrownianTilt

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : ℝ≥0} {B K : Ω → Line}

private theorem tendsto_by_error {f g h : ℕ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop (𝓝 a)) (hh : Tendsto h atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, |f k - g k| ≤ h k) : Tendsto f atTop (𝓝 a) := by
  have hs : Tendsto (fun k => f k - g k) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he hh
  simpa using hs.add hg

private theorem power_tendsto {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun k : ℕ => (k:ℝ)^m) atTop atTop :=
  (tendsto_pow_atTop hm).comp tendsto_natCast_atTop_atTop

private theorem cut_mean_limit (h : DriftLaw μ (K+B)) {a : ℝ} :
    Tendsto (fun k : ℕ => (k:ℝ)^8 * ∫ ω, currentAt ((K+B) ω)
      (cutDrift (a / (k:ℝ)^4) k) ∂μ) atTop (𝓝 (a^2/4)) := by
  obtain ⟨C,_,he⟩ := h.cut_mean
  apply tendsto_by_error tendsto_const_nhds
    ((power_tendsto (by decide : 2 ≠ 0)).const_div_atTop (C*|a|))
  filter_upwards [eventually_gt_atTop 0,
    (power_tendsto (by decide : 4 ≠ 0)).eventually_ge_atTop |a|] with k hk hk'
  have hp := he k hk (a/(k:ℝ)^4)
    (by rw [abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)^4),div_le_one (by positivity)]
        exact hk')
  have hs := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (k:ℝ)^8)
  rw [← abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^8),← abs_mul,mul_sub,
    abs_of_pos (by positivity : 0 < (k:ℝ)^8),abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)^4),
    show (k:ℝ)^8 * ((a/(k:ℝ)^4)^2 / 4) = a^2 / 4 by field_simp,
    show (k:ℝ)^8 * (C * (|a|/(k:ℝ)^4) / (k:ℝ)^6) =
      C*|a|/(k:ℝ)^2 by field_simp] at hs
  exact hs

private theorem scaled_tilt (h : Brownian μ B D) (hD : 0 < D)
    (hK : Measurable K) (hi : IndepFun K B μ) (hm : DriftLaw μ (K+B)) (b : ℝ) :
    Tendsto (fun k : ℕ => (k:ℝ)^8 *
      tiltedMean μ (continuumCurrent (K+B)) (normalGap k ∘ B) (b/(k:ℝ)^3))
      atTop (𝓝 (((D:ℝ)*b)^2/4)) := by
  have ht := (power_tendsto (by decide : 3 ≠ 0)).const_div_atTop b
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    ((ht.pow 2).const_mul (D:ℝ))
  have hl := he.mul (cut_mean_limit hm (a := (D:ℝ)*b))
  simp only [Function.comp_def,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero,one_mul] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [h.tiltedMean hD hK hi hk,show (D:ℝ)*(b/(k:ℝ)^3)/k = (D:ℝ)*b/(k:ℝ)^4 by field_simp,
    mul_left_comm]

omit [IsProbabilityMeasure μ] in
private theorem covariance_normalGap (J : Ω → ℝ) (B : Ω → Line) (k : ℕ) :
    covariance J ((normalGap k ∘ B)^2) μ =
      (k:ℝ)⁻¹ ^ 2 * covariance J ((continuumGap k ∘ B)^2) μ := by
  rw [← covariance_const_mul_right]
  congr 1
  funext ω
  simp only [Pi.pow_apply,Function.comp_apply,normalGap,mul_pow]

/-- For a window of radius k², tilt the standardized increment by ±1/k³.
The induced drifts ±D/k⁴ have mean current D²/(4k⁸) up to o(k⁻⁸). -/
theorem Brownian.continuum_covariance (h : Brownian μ B D) (hD : 0 < D)
    (hK : Measurable K) (hi : IndepFun K B μ) (hm : DriftLaw μ (K+B)) :
    Tendsto (fun k => covariance (continuumCurrent (K+B)) ((continuumGap k ∘ B)^2) μ)
      atTop (𝓝 ((D:ℝ)^2/2)) := by
  let J := continuumCurrent (K+B)
  have hJ : MemLp J 2 μ :=
    (hm.finite (drift_bound (by norm_num : |(0:ℝ)| ≤ 1))).mono_exponent (by norm_num)
  have h₀ : (∫ ω, J ω ∂μ) = 0 := by
    simpa [J,continuumCurrent] using hm.mean 0 (by norm_num)
  have hl := (scaled_tilt h hD hK hi hm 1).add (scaled_tilt h hD hK hi hm (-1))
  rw [show ((D:ℝ)*1)^2/4 + ((D:ℝ)*(-1))^2/4 = (D:ℝ)^2/2 by ring] at hl
  let C := lpNorm J 2 μ * lpNorm expMajorant 2 (gaussianReal 0 (2*D))
  apply tendsto_by_error hl (tendsto_natCast_atTop_atTop.const_div_atTop C)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp' := zero_lt_one.trans_le hp
  have hs : 1 / (k:ℝ)^3 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hp)
  have he := tiltedMean_error hJ h₀ (h.normalGap_law hk)
    (by positivity : 0 ≤ 1 / (k:ℝ)^3) hs
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (k:ℝ)^8)
  rw [← abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^8),← abs_mul,mul_sub,
    abs_of_pos (by positivity : 0 < (k:ℝ)^8),covariance_normalGap,
    show ∀ z : ℝ, (k:ℝ)^8 * ((1 / (k:ℝ)^3)^2 * ((k:ℝ)⁻¹ ^ 2 * z)) = z from
      fun _ => by field_simp,
    show ∀ x y : ℝ, (k:ℝ)^8 * (x * ((1/(k:ℝ)^3)^3 * y)) = x*y/k from
      fun _ _ => by field_simp] at ht
  rw [abs_sub_comm,← mul_add,neg_div]
  exact ht

end Response

end
end KPZ
