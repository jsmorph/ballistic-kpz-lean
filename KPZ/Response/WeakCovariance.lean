module

public import KPZ.Response.Fallback
public import KPZ.Calibration.WeakMoments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} {X Y : Ω → ℝ} {A B : ℝ}

theorem NormBound.fourth_square (h : NormBound μ X 8 A) : NormBound μ (X^2) 4 (A^2) := by
  have : ENNReal.HolderTriple 8 8 4 := by
    constructor
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  rw [pow_two,pow_two]
  exact h.mul h

theorem NormBound.square_integral [IsProbabilityMeasure μ] (h : NormBound μ X 2 A) :
    Integrable (fun x => X x ^ 2) μ ∧ (∫ x, X x ^ 2 ∂μ) ≤ A^2 := by
  have hs : NormBound μ (X^2) 1 (A^2) := by
    rw [pow_two,pow_two]
    exact h.mul h
  exact ⟨hs.finite.integrable le_rfl, (le_abs_self _).trans (hs.mean le_rfl)⟩

theorem NormBound.scale {p : ℝ≥0∞} {c : ℝ} (h : NormBound μ X p (A*c)) (hc : 0 < c) :
    NormBound μ (fun x => c⁻¹ * X x) p A := by
  apply (h.const_mul (inv_nonneg.mpr hc.le)).mono
  rw [inv_mul_le_iff₀ hc,mul_comm]

variable [IsProbabilityMeasure ν]

theorem weak_covariance {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {F G : ι → Ω → ℝ} {U V : E → ℝ}
    (h : TendstoInDistribution (fun i x => (F i x,G i x)) l (fun y => (U y,V y)) P ν)
    (hb : ∀ᶠ i in l, NormBound (P i) (F i) 4 A ∧ NormBound (P i) (G i) 4 B) :
    Tendsto (fun i => covariance (F i) (G i) (P i)) l (𝓝 (covariance U V ν)) := by
  have hf : TendstoInDistribution F l U P ν := h.continuous_comp continuous_fst
  have hg : TendstoInDistribution G l V P ν := h.continuous_comp continuous_snd
  have hfg : TendstoInDistribution (fun i => F i * G i) l (U*V) P ν :=
    h.continuous_comp (continuous_fst.mul continuous_snd)
  have h₁ := hb.mono fun i hi => (hi.1.down (by norm_num)).square_integral
  have h₂ := hb.mono fun i hi => (hi.2.down (by norm_num)).square_integral
  have hm := holder_four
  have h₃ := hb.mono fun i hi => (hi.1.mul hi.2).square_integral
  have hu := (memLp_two_iff_integrable_sq hf.aemeasurable_limit.aestronglyMeasurable).mpr
    (weak_second_moment hf h₁).1
  have hv := (memLp_two_iff_integrable_sq hg.aemeasurable_limit.aestronglyMeasurable).mpr
    (weak_second_moment hg h₂).1
  rw [covariance_eq_sub hu hv]
  apply ((weak_mean hfg h₃).sub ((weak_mean hf h₁).mul (weak_mean hg h₂))).congr'
  filter_upwards [hb] with i hi
  exact (covariance_eq_sub (hi.1.down (by norm_num)).finite
    (hi.2.down (by norm_num)).finite).symm

end Response

end
end KPZ
