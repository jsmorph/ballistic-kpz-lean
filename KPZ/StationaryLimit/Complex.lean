module

public import KPZ.Response.WeakCovariance
public import KPZ.Mixing.Phase

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Response (NormBound)
noncomputable section

open Mixing (phase continuous_phase norm_phase)

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω} {ν : Measure Λ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
private theorem combine (X : Ω → ℂ) (hx : Integrable X μ) :
    (↑(∫ w, (X w).re ∂μ) : ℂ) + (↑(∫ w, (X w).im ∂μ) : ℂ) * Complex.I = ∫ w, X w ∂μ := by
  rw [show (∫ w, (X w).re ∂μ) = (∫ w, X w ∂μ).re from integral_re hx,
    show (∫ w, (X w).im ∂μ) = (∫ w, X w ∂μ).im from integral_im hx]
  exact Complex.re_add_im _

theorem weak_complex {X : ℕ → Ω → ℂ} {Y : Λ → ℂ} {C : ℝ}
    (ht : TendstoInDistribution X atTop Y (fun _ => μ) ν)
    (hc : ∀ᶠ m in atTop, NormBound μ (fun w => ‖X m w‖) 2 C) :
    Tendsto (fun m => ∫ w, X m w ∂μ) atTop (𝓝 (∫ w, Y w ∂ν)) := by
  have hy : Integrable Y ν := by
    have hd := ht.continuous_comp continuous_norm
    have hi := (weak_second_moment hd (hc.mono fun _ h => h.square_integral)).1
    exact (integrable_norm_iff ht.aemeasurable_limit.aestronglyMeasurable).mp
      (((memLp_two_iff_integrable_sq hd.aemeasurable_limit.aestronglyMeasurable).mpr hi).integrable
        (by norm_num))
  have aux (f : ℂ → ℝ) (hf : Continuous f) (hn : ∀ z, |f z| ≤ ‖z‖) :
      Tendsto (fun m => ∫ w, f (X m w) ∂μ) atTop (𝓝 (∫ w, f (Y w) ∂ν)) := by
    have hd := ht.continuous_comp hf
    refine weak_mean (C := C^2) hd ?_
    filter_upwards [hc] with m h
    exact (h.mono_ae (hd.forall_aemeasurable m).aestronglyMeasurable
      (ae_of_all _ fun w => (hn _).trans (le_abs_self _))).square_integral
  have hr := aux Complex.re Complex.continuous_re Complex.abs_re_le_norm
  have hi := aux Complex.im Complex.continuous_im Complex.abs_im_le_norm
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  rw [combine Y hy] at h
  refine h.congr' ?_
  filter_upwards [hc] with m hm
  exact combine _ ((integrable_norm_iff (ht.forall_aemeasurable m).aestronglyMeasurable).mp
    (hm.finite.integrable (by norm_num)))

theorem weak_phase {X : ℕ → Ω → ℝ} {Y : Λ → ℝ}
    (ht : TendstoInDistribution X atTop Y (fun _ => μ) ν) :
    Tendsto (fun m => ∫ w, phase (X m w) ∂μ) atTop (𝓝 (∫ w, phase (Y w) ∂ν)) := by
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ ht.forall_aemeasurable
    ht.aemeasurable_limit).mp ht (BoundedContinuousFunction.mkOfBound
      ⟨phase,continuous_phase⟩ 2 (fun x y => (dist_le_norm_add_norm _ _).trans
        (by simp [show (1:ℝ)+1 ≤ 2 by norm_num])))

end
end KPZ.StationaryLimit
