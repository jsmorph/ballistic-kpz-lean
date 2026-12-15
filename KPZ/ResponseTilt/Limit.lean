module

public import KPZ.ResponseTilt.Dominated

@[expose] public section

namespace KPZ.ResponseTilt

open Response Equilibrium MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {V t : ℝ≥0} {ω : Slice} {u p : ℝ} {x : Heights} {i : ℤ} {R : ℕ}

def expectedGain (V t : ℝ≥0) (p : ℝ) :=
  ∫ w, gain (fun i x => walk i x + p*i) t 0 w ∂sampleLaw V t

theorem gain_eq (V t : ℝ≥0) (p : ℝ) :
    gainAt t reach p =ᵐ[sampleLaw V t] gain (fun i x => walk i x + p*i) t 0 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae t)] with w hw
  exact shift_gain hw w.1 t p le_rfl

theorem gain_integrable (V t : ℝ≥0) (p : ℝ) :
    Integrable (gain (fun i x => walk i x + p*i) t 0) (sampleLaw V t) :=
  ((gainAt_two measurable_reach V t p).integrable (by norm_num)).congr (gain_eq V t p)

theorem covariance_limit (hV : 0 < V) (t : ℝ≥0) :
    Tendsto (cutCov V t) atTop
      (𝓝 ((∫ w, term V t reach w ∂sampleLaw V t) * (V:ℝ)^2)) := by
  refine ((clipped_limit V t).mul_const ((V:ℝ)^2)).congr fun R => ?_
  rw [clipped_covariance hV,div_mul_cancel₀ _ (by positivity)]

theorem cutCov_tendsto (hV : 0 < V) (t : ℝ≥0) :
    Tendsto (cutCov V t) atTop (𝓝 (limitCov V t)) := by
  rw [limitCov,(covariance_limit hV t).limUnder_eq]
  exact covariance_limit hV t

theorem second_derivative (hV : 0 < V) (t : ℝ≥0) :
    HasDerivAt (deriv (expectedGain V t)) (limitCov V t / (V:ℝ)^2) 0 := by
  have he : expectedGain V t = meanAt V t reach :=
    funext fun p => integral_congr_ae (gain_eq V t p).symm
  rw [he,limitCov,(covariance_limit hV t).limUnder_eq,mul_div_cancel_right₀ _ (by positivity)]
  exact (radius_reach t).deriv hV

theorem response_eq (hV : 0 < V) (n : ℕ) :
    response V n = deriv (deriv (expectedGain V n)) 0 :=
  (second_derivative hV n).deriv.symm

end
end KPZ.ResponseTilt
