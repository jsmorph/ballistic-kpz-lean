module

public import KPZ.ResponseTilt.Change

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

theorem gap_square (V t : ℝ≥0) (R : ℕ) :
    (∫ w, (sampleGap R ^ 2) w ∂sampleLaw V t) = 2 * R * (V:ℝ) := by
  have hl : MeasurePreserving (sampleGap R) (sampleLaw V t) (gaussianReal 0 (2*R*V)) :=
    (endpointGap_law V R).comp measurePreserving_fst
  have he := variance_eq_sub (sampleGap_norm V t R (by norm_num : (2:ℝ≥0∞) ≠ ∞)).finite
  rw [sampleGap_mean,zero_pow (by decide : 2 ≠ 0),sub_zero,
    ← variance_id_map hl.measurable.aemeasurable,hl.map_eq,variance_id_gaussianReal] at he
  push_cast at he
  exact he.symm

theorem finite_covariance (hV : 0 < V) (t : ℝ≥0) (R : ℕ) :
    (∫ w, term V t (fun _ => R) w ∂sampleLaw V t) = cutCov V t R / (V:ℝ)^2 := by
  have hg := gain_two V t
  have hs := (sampleGap_norm V t R (by norm_num : (4:ℝ≥0∞) ≠ ∞)).sq.finite
  rw [cutCov,covariance_eq_sub hg hs,gap_square,← integral_mul_const,
    ← integral_sub (hg.integrable_mul hs) ((hg.integrable (by norm_num)).mul_const _),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  have hv := NNReal.coe_pos.mpr hV
  simp only [term,linear,quadratic,Pi.mul_apply,Pi.pow_apply,sampleGap,Function.comp_apply]
  field_simp

theorem clipped_covariance (hV : 0 < V) (t : ℝ≥0) (R : ℕ) :
    (∫ w, term V t (fun ω => min R (reach ω)) w ∂sampleLaw V t) = cutCov V t R / (V:ℝ)^2 :=
  (cap hV t R).symm.trans (finite_covariance hV t R)

end
end KPZ.ResponseTilt
