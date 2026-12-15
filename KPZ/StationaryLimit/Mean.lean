module

public import KPZ.StationaryLimit.Moments

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation
open Response (VarianceRate stationaryLaw NormBound)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

theorem gaussian_abs (hV : 0 < V) :
    (∫ x, |x| ∂gaussianReal 0 V) = √(2*(V:ℝ)/π) := by
  have hv := NNReal.coe_pos.mpr hV
  have hv₂ : 0 < 2*(V:ℝ) := by positivity
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 V) := IsGaussian.integrable_id
  have he : (∫ x : ℝ in Ioi 0, x * exp (-(2*(V:ℝ))⁻¹ * x^2)) = V := by
    have hh := integral_rpow_mul_exp_neg_mul_rpow
      (show (0:ℝ) < 2 by norm_num) (show (-1:ℝ) < 1 by norm_num) (inv_pos.mpr hv₂)
    rw [show -(1+1:ℝ)/2 = -1 by norm_num,show (1+1:ℝ)/2 = 1 by norm_num,
      Gamma_one,Real.rpow_neg_one,inv_inv] at hh
    simp only [Real.rpow_one,Real.rpow_two] at hh
    exact hh.trans (by ring)
  let f := (Ioi (0:ℝ)).indicator (fun x => x)
  have hf : Integrable f (gaussianReal 0 V) := hi.indicator measurableSet_Ioi
  have hp : (∫ x, f x ∂gaussianReal 0 V) = 1/√(2*π*V) * V := by
    unfold f
    rw [integral_gaussianReal_eq_integral_smul hV.ne']
    simp_rw [smul_eq_mul,← Set.indicator_mul_right]
    rw [integral_indicator measurableSet_Ioi]
    calc
      _ = 1/√(2*π*V) * (∫ x : ℝ in Ioi 0, x * exp (-(2*(V:ℝ))⁻¹ * x^2)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [gaussianPDFReal,sub_zero]
        ring_nf
      _ = _ := by rw [he]
  have h : (fun x : ℝ => |x|) = fun x => 2*f x - x := by
    ext x
    by_cases hx : 0 < x
    · rw [abs_of_pos hx,show f x = x from Set.indicator_of_mem hx _]
      ring
    rw [abs_of_nonpos (le_of_not_gt hx),show f x = 0 from Set.indicator_of_notMem hx _]
    ring
  rw [h,integral_sub (hf.const_mul 2) hi,integral_const_mul,hp,integral_id_gaussianReal,sub_zero]
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [sq_sqrt (by positivity),mul_pow,mul_pow,div_pow,sq_sqrt (by positivity)]
  field_simp

theorem brownian_abs (hb : Brownian.Law σ V) (hV : 0 < V) :
    (∫ f, |f 1| ∂(σ : Measure Line)) = √(2*(V:ℝ)/π) := by
  have hg := hb.gaussian.hasGaussianLaw_eval 1
  have hm : MeasurePreserving (fun f : Line => f 1) (σ : Measure Line) (gaussianReal 0 V) := by
    refine ⟨(continuous_eval_const _).measurable,?_⟩
    rw [hg.map_eq_gaussianReal,hb.centered,← covariance_self hg.aemeasurable,hb.cov]
    rw [show (V:ℝ)/2 * (|1| + |1| - |1-1|) = V by norm_num,Real.toNNReal_coe]
  exact (integral_preserving hm (f := fun x => |x|) continuous_abs.measurable).trans
    (gaussian_abs hV)

theorem brownian (V : ℝ≥0) : ∃ σ : LineLaw, Brownian.Law σ V := by
  obtain ⟨σ,hσ⟩ := standard
  exact ⟨_,scale_law (a := √(V:ℝ)) hσ (by rw [NNReal.coe_one,mul_one,sq_sqrt V.coe_nonneg])⟩

theorem c_limit (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V) :
    Tendsto (fun m : ℕ => c ρ m / √m) atTop (𝓝 √(2*(V:ℝ)/π)) := by
  obtain ⟨σ,hσ⟩ := brownian V
  obtain ⟨_,h⟩ := moving_bound hρ hV hv (tendsto_const_nhds (x := (1:ℝ))) 2
    (by norm_num) (by norm_num)
  have ht := moving (law_limit hρ hV hv hσ) (rescaled_law ρ)
    (⟨fun p => |p.2 1|,by fun_prop⟩ : C(Unit × Line,ℝ)) (tendsto_const_nhds (x := ()))
  rw [← brownian_abs hσ hV]
  refine (weak_mean ht (h.mono fun _ hi => hi.abs.square_integral)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have he (w : Profile) : rescaled m w 1 = value m w / √m := by
    simpa only [Int.cast_natCast,div_self (by positivity : (m:ℝ) ≠ 0)] using grid hm w m
  simp only [ContinuousMap.coe_mk,he,abs_div,abs_of_nonneg (sqrt_nonneg _),c,integral_div]

theorem c_variance (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V) :
    Tendsto (fun m : ℕ => π * (c ρ m)^2 / (2*m)) atTop (𝓝 (V:ℝ)) := by
  have ht := ((c_limit hρ hV hv).pow 2).const_mul (π/2)
  rw [sq_sqrt (by positivity),show π/2 * (2*(V:ℝ)/π) = V by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

theorem c_regular (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun m : ℕ => c ρ ⌊u*m⌋₊ / c ρ m) atTop (𝓝 √u) := by
  have ht := c_limit hρ hV hv
  have he : Tendsto (fun m : ℕ => u*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hu
  have hf := tendsto_nat_floor_atTop.comp he
  have hs := floor_ratio (he.eventually_ge_atTop 0) tendsto_natCast_atTop_atTop
    (u := u) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with m hm
      exact (mul_div_cancel_right₀ u (by positivity : (m:ℝ) ≠ 0)).symm))
  have hp := NNReal.coe_pos.mpr hV
  have hm := ((ht.comp hf).div ht (by positivity)).mul hs.sqrt
  rw [div_self (by positivity),one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 0,hf.eventually_gt_atTop 0] with m hm hk
  simp only [Function.comp_apply,Pi.div_apply] at hk ⊢
  rw [sqrt_div (by positivity)]
  field_simp

end
end KPZ.StationaryLimit
