module

public import KPZ.AiryTransform

public section

namespace KPZ.AiryOne

open KPZDirectedLandscape MeasureTheory Set FourierTransform AiryTransform
open scoped ComplexInnerProductSpace
noncomputable section

variable {d e c l : ℝ}

private theorem reflected_mem (he : 0 < e) (v : ℝ) :
    MemLp (fun t => vertical e v (-t)) 2 volume :=
  (memLp_vertical he v).comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))

private def reflected (he : 0 < e) (v : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (reflected_mem he v).toLp _

private theorem fourier_reflected (he : 0 < e) (v : ℝ) :
    ⇑(𝓕 (reflected he v) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun s : ℝ =>
      ((2*Real.pi * Real.exp (e/2*(-(2*Real.pi*s))) * Airy.airyAi (v-2*Real.pi*s) : ℝ) : ℂ) := by
  have hi : Integrable (fun t => vertical e v (-t)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (integrable_vertical he v)
  filter_upwards [Airy.fourierL2_ae_eq_integral_of_integrable hi (reflected_mem he v)] with s hs
  refine hs.trans ?_
  have h := fourier_at he v (-s)
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding] at h
  simpa only [Function.comp_apply,mul_neg,neg_mul,neg_neg,sub_eq_add_neg] using h

private def product (d u v s : ℝ) : ℝ :=
  Real.exp (d*s) * Airy.airyAi (u+s) * Airy.airyAi (v-s)

private theorem transformed (hd : 0 < d) (he : 0 < e) (u v : ℝ) :
    ⟪𝓕 (reflected he v),𝓕 (wave hd u)⟫ =
      ((2*Real.pi * ∫ s, product (d/2-e/2) u v s : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ s : ℝ, (((2*Real.pi)^2 * product (d/2-e/2) u v (2*Real.pi*s) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [fourier_wave hd u,fourier_reflected he v] with s hu hv
      rw [RCLike.inner_apply,hu,hv,Complex.conj_ofReal,← Complex.ofReal_mul]
      have h : Real.exp ((d/2-e/2)*(2*Real.pi*s)) =
          Real.exp (d/2*(2*Real.pi*s)) * Real.exp (e/2*(-(2*Real.pi*s))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [product,h]
      congr 1
      ring
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,
        Measure.integral_comp_mul_left (product (d/2-e/2) u v) (2*Real.pi),
        abs_of_pos (inv_pos.mpr Real.two_pi_pos),smul_eq_mul]
      congr 1
      field_simp [Real.pi_ne_zero]

private theorem exponent {c : ℂ} (hc : c ^ 3 = 2) (z k u v : ℂ) :
    (z+k)^3/3-u*(z+k) + ((z-k)^3/3-v*(z-k)) =
      (v-u)*k + ((c*z)^3/3-((u+v-2*k^2)/c)*(c*z)) := by
  have h : c ≠ 0 := by
    intro h
    simp [h] at hc
  rw [mul_pow,hc,div_mul_eq_mul_div, mul_left_comm _ c z, mul_div_cancel_left₀ _ h]
  ring

private theorem pair_vertical (hc : 0 < c) (h : c^3 = 2) (hl : 0 < l) (u v k t : ℝ) :
    ⟪vertical (2*(l-k)) v (-t),vertical (2*(l+k)) u t⟫ =
      ((2*Real.pi*Real.exp ((v-u)*k) : ℝ) : ℂ) *
        Airy.airyVerticalIntegrand ⟨c*l,mul_pos hc hl⟩ ((u+v-2*k^2)/c) (c*t) := by
  rw [RCLike.inner_apply]
  simp only [vertical,Airy.airyVerticalIntegrand,← Complex.exp_conj,map_div₀,map_ofNat,
    map_pow,map_add,map_mul,map_sub,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
    neg_mul_neg,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_ofNat]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [mul_comm (2 * (Real.pi : ℂ)) (Complex.exp _),
    mul_assoc (Complex.exp _) (2 * (Real.pi : ℂ)),mul_div_cancel₀ _ hπ,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  convert exponent (c := c) (by exact_mod_cast h)
    ((l : ℂ) + t*Complex.I) k u v using 1 <;> ring

private theorem physical (hc : 0 < c) (h : c^3 = 2) (hl : 0 < l) (u v k : ℝ)
    (hd : 0 < 2*(l+k)) (he : 0 < 2*(l-k)) :
    ⟪reflected he v,wave hd u⟫ =
      ((2*Real.pi*Real.exp ((v-u)*k) * Airy.airyAi ((u+v-2*k^2)/c) / c : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hw : (∫ t, ⟪reflected he v t,wave hd u t⟫) =
      ∫ t, ⟪vertical (2*(l-k)) v (-t),vertical (2*(l+k)) u t⟫ := by
    apply integral_congr_ae
    filter_upwards [(reflected_mem he v).coeFn_toLp,(memLp_vertical hd u).coeFn_toLp]
      with t hv hu
    exact congrArg₂ (inner ℂ) hv hu
  rw [hw]
  simp_rw [pair_vertical hc h hl,integral_const_mul]
  rw [Measure.integral_comp_mul_left
    (Airy.airyVerticalIntegrand ⟨c*l,mul_pos hc hl⟩ ((u+v-2*k^2)/c)) c,
    abs_of_pos (inv_pos.mpr hc),Airy.airyAi_vertical,Complex.real_smul]
  push_cast
  ring

theorem convolution (hc : 0 < c) (h : c^3 = 2) (u v d : ℝ) :
    (∫ s, Real.exp (d*s) * Airy.airyAi (u+s) * Airy.airyAi (v-s)) =
      Real.exp ((v-u)*d/2) * Airy.airyAi ((u+v-d^2/2)/c) / c := by
  let k := d/2
  let l := 1+|k|
  have hl : 0 < l := by unfold l; positivity
  have hd : 0 < 2*(l+k) := by unfold l; linarith [neg_le_abs k]
  have he : 0 < 2*(l-k) := by unfold l; linarith [le_abs_self k]
  have hp := Lp.inner_fourier_eq (reflected he v) (wave hd u)
  rw [transformed,physical hc h hl,Complex.ofReal_inj,
    show 2*(l+k)/2-2*(l-k)/2 = d by unfold k; ring,
    show (v-u)*k = (v-u)*d/2 by unfold k; ring,
    show 2*k^2 = d^2/2 by unfold k; ring] at hp
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  exact hp.trans (by ring)

end
end KPZ.AiryOne
