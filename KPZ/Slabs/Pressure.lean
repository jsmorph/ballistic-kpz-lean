module

public import KPZ.Slabs.Comparison
public import KPZ.Calibration.Reduction
public import KPZ.HeightMoments.Joint

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

theorem pressure : FinitePressure :=
  (local_passage (by norm_num : (0.99:ℝ) < 1)).estimates_of_fixed.finite_pressure beta_growth

/-- Proposition 37.1 for the free height. -/
theorem pressure_error (z : ℝ) (hz : 0 < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ T : ℝ≥0, 2 ≤ T →
      0 ≤ T * normalizedPressure z n - log (∫ ω, exp (z * scaledHeight T n ω) ∂clocks (T*n)) ∧
      T * normalizedPressure z n - log (∫ ω, exp (z * scaledHeight T n ω) ∂clocks (T*n)) ≤
        C * log (2*T) := by
  obtain ⟨C,hC,h⟩ := pressure z hz
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n he hn T hT
  rw [scaledHeight_exp]
  exact ⟨sub_nonneg.mpr (slabLogMGF_le hz.le (lt_of_lt_of_le (by norm_num) hT) hn),he T hT⟩

variable {ν : FieldLaw} {μ : ProbabilityMeasure ℝ} {a : ℝ} {k : ℕ → ℕ}

theorem Realizes.coefficient (h : Realizes ν μ a) (ha : 0 < a)
    (hk : Tendsto k atTop atTop) (hf : Tendsto (fun j => fieldLaw (k j)) atTop (𝓝 ν))
    (hμ : GOERightTail (μ : Measure ℝ)) : a = cubeScale 3 := by
  have hl : Tendsto (fun j => (k j:ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have he : Tendsto (fun j => fieldLaw (index (k j))) atTop (𝓝 ν) := by simpa [index] using hf
  exact (h.transfer hl he).coefficient ha hl beta_growth pressure hμ

theorem FlatComparison.regular (h : FlatComparison μ) (hμ : GOERightTail (μ : Measure ℝ))
    (u : ℝ≥0) (hu : 0 < u) :
    Tendsto (fun t => beta (u*t)/beta t) atTop (𝓝 (cubeScale u)) :=
  regular_beta beta_growth (fun _ hz => h.subsequence.pressure beta_growth pressure hμ hz) u hu

theorem FlatComparison.standard (h : FlatComparison μ) (hμ : GOERightTail (μ : Measure ℝ)) :
    StandardLaw μ := by
  have hc := HeightMoments.calibration_tail
  have hb := h.subsequence.beta_limit beta_growth pressure hμ hc
  have hs : Tendsto (fun t => sigma t/beta t) atTop
      (𝓝 (cubeScale 3 * √(lawVariance μ))) :=
    h.subsequence.deviation_limit beta_growth pressure hμ hc
  have hv := sqrt_pos.mpr (variance_positive hμ (hb.finite 2))
  have hp := cubeScale_pos (by norm_num : (0:ℝ≥0) < 3)
  have he := mul_pos hp hv
  constructor
  · have hl : Tendsto (fun t => beta t/sigma t) atTop
        (𝓝 (cubeScale 3 * √(lawVariance μ))⁻¹) := by
      simpa only [inv_div] using hs.inv₀ he.ne'
    have hh := hb.rescale (Eventually.of_forall fun t => (beta_pos t).ne') hl
    rwa [show (cubeScale 3 * √(lawVariance μ))⁻¹*cubeScale 3 =
      1/√(lawVariance μ) by field_simp] at hh
  intro u hu
  have hr := (((hs.comp (tendsto_id.const_mul_atTop hu)).div hs he.ne').mul (h.regular hμ u hu))
  rw [div_self he.ne',one_mul] at hr
  refine hr.congr fun t => ?_
  have ht := beta_pos t
  have ht' := beta_pos (u*t)
  simp only [Pi.div_apply,Function.comp_apply,id_eq]
  field_simp

end
end KPZ.Slabs
