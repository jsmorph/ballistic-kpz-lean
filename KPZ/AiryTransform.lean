module

public import KPZDirectedLandscape.Airy.Vertical.Ai
public import KPZDirectedLandscape.Airy.KernelTransform.FourierCompatibility
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

namespace KPZ.AiryTransform

open KPZDirectedLandscape MeasureTheory Set FourierTransform
open scoped ComplexInnerProductSpace
noncomputable section

variable {d : ℝ}

/-- The vertical Airy contour at real part `d/2`. -/
def vertical (d u t : ℝ) : ℂ :=
  let z := ((d/2 : ℝ) : ℂ) + (t : ℂ)*Complex.I
  Complex.exp (z^3/3 - (u : ℂ)*z)

theorem continuous_vertical (d u : ℝ) : Continuous (vertical d u) := by
  unfold vertical
  fun_prop

theorem norm_vertical (d u t : ℝ) :
    ‖vertical d u t‖ = Real.exp ((d/2)^3/3-d/2*u) * Real.exp (-(d/2)*t^2) := by
  simp only [vertical,Complex.norm_exp,Airy.airy_vertical_exponent_re]
  rw [sub_eq_add_neg _ (d/2*t^2),Real.exp_add,neg_mul]

theorem integrable_vertical (hd : 0 < d) (u : ℝ) : Integrable (vertical d u) := by
  rw [← integrable_norm_iff (continuous_vertical d u).aestronglyMeasurable]
  simp_rw [norm_vertical]
  exact (integrable_exp_neg_mul_sq (half_pos hd)).const_mul _

theorem memLp_vertical (hd : 0 < d) (u : ℝ) : MemLp (vertical d u) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_vertical d u).aestronglyMeasurable]
  have h (t : ℝ) : Real.exp (-(d/2)*t^2)^2 = Real.exp (-d*t^2) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [norm_vertical,mul_pow,h]
  exact (integrable_exp_neg_mul_sq hd).const_mul _

def wave (hd : 0 < d) (u : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_vertical hd u).toLp _

theorem fourier_at (hd : 0 < d) (u s : ℝ) :
    (∫ t : ℝ, Complex.exp (-Complex.I * ((2*Real.pi*s*t : ℝ) : ℂ)) * vertical d u t) =
      ((2*Real.pi * Real.exp (d/2*(2*Real.pi*s)) * Airy.airyAi (u+2*Real.pi*s) : ℝ) : ℂ) := by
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

theorem fourier_wave (hd : 0 < d) (u : ℝ) :
    ⇑(𝓕 (wave hd u) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun s : ℝ =>
      ((2*Real.pi * Real.exp (d/2*(2*Real.pi*s)) * Airy.airyAi (u+2*Real.pi*s) : ℝ) : ℂ) := by
  filter_upwards [Airy.fourierL2_ae_eq_integral_of_integrable
    (integrable_vertical hd u) (memLp_vertical hd u)] with s hs
  exact hs.trans (fourier_at hd u s)

end
end KPZ.AiryTransform
