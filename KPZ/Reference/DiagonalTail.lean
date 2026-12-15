module

public import KPZ.Reference.TangentBound

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℝ} {s K : ℝ}

theorem positive_mean [IsFiniteMeasure μ] (hi : Integrable X μ) (hs : 0 < s) (hK : 0 ≤ K)
    (h : (∫⁻ w, weight s (X w) ∂μ) ≤ ENNReal.ofReal K) :
    s * (∫ w, max (X w) 0 ∂μ) ≤ K := by
  rw [← integral_const_mul,← ENNReal.ofReal_le_ofReal_iff hK,
    ofReal_integral_eq_lintegral_ofReal (f := fun w => s * max (X w) 0) ((hi.sup (integrable_const 0)).const_mul s)
      (ae_of_all _ fun w => mul_nonneg hs.le (le_max_right _ _))]
  apply le_trans _ h
  apply lintegral_mono
  intro w
  apply ENNReal.ofReal_le_ofReal
  rw [mul_max_of_nonneg _ _ hs.le,mul_zero]
  exact max_le (by linarith only [add_one_le_exp (s*X w)]) (exp_pos _).le

variable {D : ℝ} {b : Rate} {l : ℕ} {i : ℤ}

theorem diagonal_upper (hD : 2 ≤ D) (hm : (l:ℝ) ≤ D^3)
    (hj : |2*(i:ℝ)-l| ≤ 1) (hb : |2*b.val-1| ≤ 1/(2*D)) (r : ℝ) :
    (process b).real {w | r*D ≤ height l w i} ≤ 2 * exp (2-r/4) := by
  have hd : 0 < D := by linarith
  have hs : 0 < 1/(4*D) := by positivity
  have hu := diagonal_moment hD hm hj hb
  have hg : Measurable (fun w => weight (1/(4*D)) (height l w i)) := by unfold height; fun_prop
  have ht := (mul_meas_ge_le_lintegral hg (ENNReal.ofReal (exp (r/4)))).trans hu
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal
    (by positivity)] at hh
  refine le_trans (b := (process b).real {w |
    ENNReal.ofReal (exp (r/4)) ≤ weight (1/(4*D)) (height l w i)}) ?_ ?_
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    have he := weight_le hs.le (show r*D ≤ height l w i from hw)
    rw [weight,show 1/(4*D)*(r*D) = r/4 by field_simp] at he
    exact he
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),mul_comm]
  exact hh

theorem diagonal_mean (hD : 2 ≤ D) (hm : (l:ℝ) ≤ D^3)
    (hj : |2*(i:ℝ)-l| ≤ 1) (hb : |2*b.val-1| ≤ 1/(2*D)) :
    (∫ w, |height l w i| ∂process b) ≤ 152*D := by
  have hd : 0 < D := by linarith
  have hs : 0 < 1/(4*D) := by positivity
  obtain ⟨hi,he⟩ := output_mean b l i
  have hp := positive_mean hi hs (by positivity) (diagonal_moment hD hm hj hb)
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at hp
  have hx := diagonal_tangent hD (by positivity) hm hj
    (hb.trans (one_div_le_one_div_of_le hd (by linarith)))
  have ha := b.property.1
  have hc := sub_pos.mpr b.property.2
  have hm : (i:ℝ)*slope b+l*(1/b.val-2) = tangent l i b.val := by
    unfold slope tangent
    ring
  have he' : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [exp_one_lt_three,exp_pos 1]
  rw [hm] at he
  have hu : (∫ w, |height l w i| ∂process b) =
      2*(∫ w, max (height l w i) 0 ∂process b) - (∫ w, height l w i ∂process b) := by
    have h₂ : Integrable (fun w => 2 * max (height l w i) 0) (process b) :=
      (hi.sup (integrable_const 0)).const_mul _
    rw [← integral_const_mul,← integral_sub h₂ hi]
    exact integral_congr_ae (ae_of_all _ fun w => by
      change |height l w i| = 2*max (height l w i) 0 - height l w i
      grind)
  rw [hu,he]
  linarith only [hp,(abs_le.mp hx).1,mul_le_mul_of_nonneg_right he' hd.le]

theorem diagonal_lower (hD : 2 ≤ D) (hm : (l:ℝ) ≤ D^3)
    (hj : |2*(i:ℝ)-l| ≤ 1) (hb : |2*b.val-1| ≤ 1/(2*D)) :
    (process b).real {w | height l w i < -(800*D)} ≤ 1/4 := by
  have hd : 0 < D := by linarith
  have h := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
    (output_mean b l i).1.abs (800*D)).trans (diagonal_mean hD hm hj hb)
  refine le_trans (b := (process b).real {w | 800*D ≤ |height l w i|}) ?_ ?_
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    change height l w i < -(800*D) at hw
    exact le_trans (le_neg.mpr hw.le) (neg_le_abs (height l w i))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 800*D)
  linarith only [h,hd]

end
end KPZ.Reference
