module

public import KPZ.Intrinsic.Supremum
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

variable {q : ℝ} {μ : ℕ → FieldLaw} {ν : FieldLaw} {L : ℝ≥0∞}

theorem supPower_lower (hp : 0 < p) (hpq : p ≤ q) (f : Passage) :
    supPower K p f ≤ 1 + supPower K q f := by
  apply iSup_le
  intro x
  rcases le_total |f x| 1 with hx|hx
  · exact le_add_right (ENNReal.ofReal_le_one.mpr
      (Real.rpow_le_one (abs_nonneg _) hx hp.le))
  exact le_add_left (le_iSup_of_le x (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le hx hpq)))

theorem supPower_moment_le (hp : 0 < p) (hpq : p ≤ q) (ν : FieldLaw)
    (h : (∫⁻ f, supPower K q f ∂(ν : Measure Passage)) ≤ L) :
    (∫⁻ f, supPower K p f ∂(ν : Measure Passage)) ≤ 1+L := by
  apply (lintegral_mono (supPower_lower hp hpq)).trans
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add_right h _

theorem supPower_limit (hk : IsCompact K) (hp : 0 < p) (hμ : Tendsto μ atTop (𝓝 ν))
    (h : ∀ᶠ n in atTop, (∫⁻ f, supPower K p f ∂(μ n : Measure Passage)) ≤ L) :
    (∫⁻ f, supPower K p f ∂(ν : Measure Passage)) ≤ L := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hc : Continuous (fun f : Passage => ‖f.restrict K‖^p) :=
    (Real.continuous_rpow_const hp.le).comp (ContinuousMap.continuous_restrict K).norm
  simp only [supPower_norm _ hp] at h ⊢
  apply le_trans _ (liminf_le_of_frequently_le' h.frequently)
  exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hc
    (fun f => by positivity)
    (fun _ hg => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hg)

theorem supPower_measurable (hk : IsCompact K) (hp : 0 < p) :
    Measurable (supPower K p) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  simp_rw [funext fun f => supPower_norm (K := K) f hp]
  exact ((ContinuousMap.continuous_restrict K).norm.measurable.pow_const p).ennreal_ofReal

end
end KPZ.Intrinsic
