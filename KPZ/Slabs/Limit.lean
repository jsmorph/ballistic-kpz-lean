module

public import KPZ.Slabs.Tests

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {t u : Time} {F : Passage} {η : ℝ} {ν : FieldLaw} {n k : ℕ}
  {r : ℕ → ℝ≥0} {T : ℝ≥0}

theorem test_upper (t : Time) (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun j => fieldLaw (index (r j))) atTop (𝓝 ν))
    (he : 0 < η) (hh : ∀ᵐ F ∂(ν : Measure Passage), Free.Coercive η F)
    (f : BoundedContinuousFunction ℝ ℝ) {b : ℝ}
    (hb : (∫ F, f (maximum t F) ∂(ν : Measure Passage)) < b) :
    ∀ᶠ j in atTop, (∫ ρ, f (sample t (r j) ρ) ∂process) < b := by
  have hε : Tendsto (fun ε : ℝ =>
      (∫ F, f (maximum t F) ∂(ν : Measure Passage)) + 2*‖f‖*ε) (𝓝[>] 0)
      (𝓝 (∫ F, f (maximum t F) ∂(ν : Measure Passage))) := by
    simpa only [mul_zero,add_zero,id_eq] using
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (2*‖f‖)).const_add
        (∫ F, f (maximum t F) ∂(ν : Measure Passage))
  obtain ⟨ε,hε,hb'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and (hε.eventually_lt_const hb)).exists
  obtain ⟨m,hm,hm'⟩ := ((bracket t ε hε).and
    (((maximum_limit f t he hh).add_const (2*‖f‖*ε)).eventually_lt_const hb')).exists
  filter_upwards [hr.eventually hm,((window_limit f t m hr hf).add_const (2*‖f‖*ε)).eventually_lt_const hm']
    with j hj hj'
  exact (integral_bound f (measurable_sample _ _) (measurable_interval m t (r j)) hj).trans_lt hj'

theorem test_limit (t : Time) (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun j => fieldLaw (index (r j))) atTop (𝓝 ν))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun j => ∫ ρ, f (sample t (r j) ρ) ∂process) atTop
      (𝓝 (∫ F, f (maximum t F) ∂(ν : Measure Passage))) := by
  obtain ⟨η,he,hh⟩ := Free.coercive Centered.tail Geodesics.pressure
    (Eventually.of_forall fun _ => by simp) (index_large.comp hr) hf
  apply tendsto_order.mpr
  refine ⟨fun b hb => ?_,fun _ h => test_upper t hr hf he hh f h⟩
  have hb' : (∫ F, (-f) (maximum t F) ∂(ν : Measure Passage)) < -b := by simpa [integral_neg] using hb
  simpa [integral_neg] using test_upper t hr hf he hh (-f) hb'

theorem limit (hT : 0 < T) (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun j => fieldLaw (index (r j))) atTop (𝓝 ν)) :
    TendstoInDistribution (fun j => scaledHeight T (r j)) atTop (maximum ⟨T,hT⟩)
      (fun j => clocks (T*r j)) (ν : Measure Passage) := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun j => by unfold scaledHeight; fun_prop) (measurable_maximum _).aemeasurable).mpr
  intro f
  simp_rw [integral_sample f hT]
  exact test_limit _ hr hf f

end
end KPZ.Slabs
