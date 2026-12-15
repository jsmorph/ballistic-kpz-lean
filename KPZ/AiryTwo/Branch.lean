module

public import KPZ.AiryTwo.Defs
import KPZ.AiryTransform

public section

namespace KPZ.AiryTwo

open KPZDirectedLandscape MeasureTheory Set FourierTransform
open scoped ComplexInnerProductSpace
noncomputable section

variable {d : ℝ}

open AiryTransform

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
