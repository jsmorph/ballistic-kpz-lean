module

public import KPZ.AiryTwo.Defs
import KPZDirectedLandscape.Airy.KernelTransform.FourierCompatibility
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

public section

namespace KPZ.AiryTwo

open KPZDirectedLandscape MeasureTheory Set FourierTransform
open scoped ComplexInnerProductSpace
noncomputable section

variable {d : ℝ}

/-- The vertical Airy contour at real part `d/2`. -/
private def vertical (d u t : ℝ) : ℂ :=
  let z := ((d/2 : ℝ) : ℂ) + (t : ℂ)*Complex.I
  Complex.exp (z^3/3 - (u : ℂ)*z)

private theorem continuous_vertical (d u : ℝ) : Continuous (vertical d u) := by
  unfold vertical
  fun_prop

private theorem norm_vertical (d u t : ℝ) :
    ‖vertical d u t‖ = Real.exp ((d/2)^3/3-d/2*u) * Real.exp (-(d/2)*t^2) := by
  simp only [vertical,Complex.norm_exp,Airy.airy_vertical_exponent_re]
  rw [sub_eq_add_neg _ (d/2*t^2),Real.exp_add,neg_mul]

private theorem integrable_vertical (hd : 0 < d) (u : ℝ) : Integrable (vertical d u) := by
  rw [← integrable_norm_iff (continuous_vertical d u).aestronglyMeasurable]
  simp_rw [norm_vertical]
  exact (integrable_exp_neg_mul_sq (half_pos hd)).const_mul _

private theorem memLp_vertical (hd : 0 < d) (u : ℝ) : MemLp (vertical d u) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_vertical d u).aestronglyMeasurable]
  have h (t : ℝ) : Real.exp (-(d/2)*t^2)^2 = Real.exp (-d*t^2) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [norm_vertical,mul_pow,h]
  exact (integrable_exp_neg_mul_sq hd).const_mul _

private def wave (hd : 0 < d) (u : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_vertical hd u).toLp _

private theorem fourier_wave (hd : 0 < d) (u : ℝ) :
    ⇑(𝓕 (wave hd u) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun s : ℝ =>
      ((2*Real.pi * Real.exp (d/2*(2*Real.pi*s)) * Airy.airyAi (u+2*Real.pi*s) : ℝ) : ℂ) := by
  filter_upwards [Airy.fourierL2_ae_eq_integral_of_integrable
    (integrable_vertical hd u) (memLp_vertical hd u)] with s hs
  refine hs.trans ?_
  rw [Complex.ofReal_mul,← Airy.airyAi_vertical ⟨d/2,half_pos hd⟩,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [vertical,Airy.airyVerticalIntegrand,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [mul_comm (2 * (Real.pi : ℂ)) (Complex.exp _),
    mul_assoc (Complex.exp _) (2 * (Real.pi : ℂ)),mul_div_cancel₀ _ hπ,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

private def product (d u v s : ℝ) : ℝ :=
  Real.exp (d*s) * Airy.airyAi (u+s) * Airy.airyAi (v+s)

private theorem transformed (hd : 0 < d) (u v : ℝ) :
    ⟪𝓕 (wave hd u),𝓕 (wave hd v)⟫ =
      ((2*Real.pi * ∫ s, product d u v s : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ s : ℝ, (((2*Real.pi)^2 * product d u v (2*Real.pi*s) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [fourier_wave hd u,fourier_wave hd v] with s hu hv
      rw [RCLike.inner_apply,hu,hv,Complex.conj_ofReal,← Complex.ofReal_mul]
      have he : Real.exp (d*(2*Real.pi*s)) = Real.exp (d/2*(2*Real.pi*s))^2 := by
        rw [sq,← Real.exp_add]
        congr 1
        ring
      rw [product,he]
      congr 1
      ring
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,
        Measure.integral_comp_mul_left (product d u v) (2*Real.pi),
        abs_of_pos (inv_pos.mpr Real.two_pi_pos),smul_eq_mul]
      congr 1
      field_simp [Real.pi_ne_zero]

private theorem pair_vertical (d u v t : ℝ) :
    ⟪vertical d u t,vertical d v t⟫ =
      Complex.exp (((d^3/12 - d*(u+v)/2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((u-v : ℝ) : ℂ) * (t : ℂ)) *
         Complex.exp (-(d : ℂ) * (t : ℂ)^2)) := by
  rw [RCLike.inner_apply]
  simp only [vertical,← Complex.exp_conj,map_div₀,map_ofNat,map_pow,map_add,map_mul,
    map_sub,Complex.conj_ofReal,Complex.conj_I]
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (d : ℂ) * (t : ℂ)^2 * Complex.I_sq

private theorem gaussian (hd : 0 < d) (u v : ℝ) :
    ⟪wave hd u,wave hd v⟫ =
      ((Real.sqrt (Real.pi/d) * Real.exp (-((u-v)^2)/(4*d)-d*(u+v)/2+d^3/12) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have he : (∫ t, ⟪wave hd u t,wave hd v t⟫) =
      ∫ t, ⟪vertical d u t,vertical d v t⟫ := by
    apply integral_congr_ae
    filter_upwards [(memLp_vertical hd u).coeFn_toLp,(memLp_vertical hd v).coeFn_toLp]
      with t hu hv
    exact congrArg₂ (inner ℂ) hu hv
  rw [he]
  simp_rw [pair_vertical,integral_const_mul]
  rw [fourierIntegral_gaussian (b := (d : ℂ)) (by simpa using hd)]
  have hs : ((Real.sqrt (Real.pi/d) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / d) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [Complex.ofReal_mul,hs,Complex.ofReal_exp,mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem heat_normalization (hd : 0 < d) :
    Real.sqrt (Real.pi/d) = (2*Real.pi) / Real.sqrt (4*Real.pi*d) := by
  rw [eq_div_iff (by positivity),← Real.sqrt_mul (by positivity),
    show Real.pi/d*(4*Real.pi*d) = (2*Real.pi)^2 by field_simp; ring,
    Real.sqrt_sq Real.two_pi_pos.le]

theorem full_integral (hd : 0 < d) (u v : ℝ) :
    (∫ s : ℝ, Real.exp (d*s) * Airy.airyAi (u+s) * Airy.airyAi (v+s)) =
      Real.exp (-((u-v)^2)/(4*d) - d*(u+v)/2 + d^3/12) / Real.sqrt (4*Real.pi*d) := by
  have h := Lp.inner_fourier_eq (wave hd u) (wave hd v)
  rw [transformed,gaussian,Complex.ofReal_inj,heat_normalization hd] at h
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  exact h.trans (by ring)

theorem full_integrable (hd : 0 < d) (u v : ℝ) :
    Integrable (fun s : ℝ => Real.exp (d*s) * Airy.airyAi (u+s) * Airy.airyAi (v+s)) := by
  by_contra hn
  have he := full_integral hd u v
  rw [integral_undef hn] at he
  exact (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).ne he

theorem extended_eq (x y u v : ℝ) :
    extended x y u v =
      if y ≤ x then
        ∫ s in Ici (0 : ℝ), Real.exp ((y-x)*s) * Airy.airyAi (u+s) * Airy.airyAi (v+s)
      else
        -(∫ s in Iic (0 : ℝ), Real.exp ((y-x)*s) * Airy.airyAi (u+s) * Airy.airyAi (v+s)) := by
  rcases le_or_gt y x with h|h
  · simp [extended,h,h.not_gt]
  have hd := sub_pos.mpr h
  rw [extended,ite_eq_left h,ite_eq_right h.not_ge,← full_integral hd,
    integral_Ici_eq_integral_Ioi,
    ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) (full_integrable hd u v),compl_Iic]
  ring

end
end KPZ.AiryTwo
