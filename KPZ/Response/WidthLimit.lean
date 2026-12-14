module

public import KPZ.Response.FixedWindow
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

private theorem gaussian_char_norm (V : ℝ≥0) :
    ‖charFun (gaussianReal 0 V) 1‖ = exp (-(V:ℝ) / 2) := by
  rw [charFun_gaussianReal,Complex.norm_exp]
  simp [neg_div]

theorem gaussian_variance_limit {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : ℕ → Measure Ω} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure E} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → ℝ} {Y : E → ℝ} {V : ℕ → ℝ≥0} {D : ℝ≥0}
    (h : TendstoInDistribution X atTop Y μ ν)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (V i)) (μ i))
    (hY : HasLaw Y (gaussianReal 0 D) ν) :
    Tendsto (fun i => (V i : ℝ)) atTop (𝓝 (D:ℝ)) := by
  have ht := (h.tendsto_charFun 1).norm
  simp only [(fun i => (hX i).map_eq),hY.map_eq,gaussian_char_norm] at ht
  have hl := (ht.log (exp_pos _).ne').const_mul (-2)
  simpa only [log_exp,show ∀ x : ℝ, -2 * (-x / 2) = x from fun x => by ring] using hl

def gapVariance (V : ℝ≥0) (n R : ℕ) : ℝ≥0 :=
  NNReal.mk ((beta n)⁻¹ ^ 2) (sq_nonneg _) * (2*R*V)

theorem gapVariance_eq (V : ℝ≥0) (n R : ℕ) :
    (gapVariance V n R : ℝ) = 2 * (V:ℝ) * R / beta n ^ 2 := by
  simp only [gapVariance,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,NNReal.coe_mk,
    inv_pow,div_eq_mul_inv]
  ring

theorem sampleGap_scaled (V : ℝ≥0) (n R : ℕ) :
    HasLaw (fun p => (beta n)⁻¹ * sampleGap R p)
      (gaussianReal 0 (gapVariance V n R)) (sampleLaw V n) := by
  have hg : MeasurePreserving (sampleGap R) (sampleLaw V n) (gaussianReal 0 (2*R*V)) :=
    (endpointGap_law V R).comp measurePreserving_fst
  have hm : MeasurePreserving (fun x : ℝ => (beta n)⁻¹*x)
      (gaussianReal 0 (2*R*V)) (gaussianReal 0 (gapVariance V n R)) := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  exact (hm.comp hg).hasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {V D : ℝ≥0} {J Δ : Ω → ℝ} {f : ℕ → ℕ}

theorem width_limit_of_joint
    (h : TendstoInDistribution (fun i => jointSample 1 (f i)) atTop
      (fun x => (J x,Δ x)) (fun i => sampleLaw V (f i)) ν)
    (hΔ : HasLaw Δ (gaussianReal 0 (2*D)) ν) :
    Tendsto (fun i => (V:ℝ) * fixedRadius 1 (f i) / beta (f i)^2) atTop (𝓝 (D:ℝ)) := by
  have ht := gaussian_variance_limit (h.continuous_comp continuous_snd)
    (fun i => sampleGap_scaled V (f i) (fixedRadius 1 (f i))) hΔ
  simp only [gapVariance_eq,NNReal.coe_mul,NNReal.coe_ofNat] at ht
  rw [show (D:ℝ) = 2 * (D:ℝ) / 2 by ring]
  apply (ht.div_const 2).congr'
  exact Eventually.of_forall fun _ => by ring

theorem widthUpper_of_limit (hV : 0 < V)
    (h : Tendsto (fun n : ℕ => (V:ℝ) * fixedRadius 1 n / beta n^2) atTop (𝓝 (D:ℝ))) :
    WidthUpper := by
  have hv := NNReal.coe_pos.mpr hV
  refine ⟨((D:ℝ)+1)/V,by positivity,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (by linarith : (D:ℝ) < D+1))] with n hn
  have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
  have he : spatialWidth n ≤ fixedRadius 1 n := by simpa using fixedRadius_lower 1 n
  exact he.trans (by rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm]
                     exact (div_le_iff₀ (by positivity)).mp hn.le)

end Response

end
end KPZ
