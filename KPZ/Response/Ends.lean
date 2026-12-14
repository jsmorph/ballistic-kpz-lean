module

public import KPZ.Response.NormBound
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G I O Z : Ω → ℝ}

private theorem centered_product (hG : MemLp G 2 μ) (hI : MemLp I 4 μ) (hZ : MemLp Z 4 μ)
    (hi : IndepFun (fun ω => (G ω,I ω)) Z μ) (hz : (∫ ω, Z ω ∂μ) = 0) :
    covariance G (I*Z) μ = 0 := by
  have := holder_four
  have h₁ : IndepFun (G*I) Z μ := hi.comp (measurable_fst.mul measurable_snd) measurable_id
  have h₂ : IndepFun I Z μ := hi.comp measurable_snd measurable_id
  have he := h₁.integral_mul_eq_mul_integral
    (hG.aestronglyMeasurable.mul hI.aestronglyMeasurable) hZ.aestronglyMeasurable
  have he' := h₂.integral_mul_eq_mul_integral hI.aestronglyMeasurable hZ.aestronglyMeasurable
  rw [covariance_eq_sub hG (hI.mul hZ),← mul_assoc,he,he',hz]
  ring

/-- The middle increment `I` may depend on the localized gain `G`, and the outer
increment `O` may depend on the change `Z` at the endpoints. -/
theorem covariance_ends (hG : MemLp G 2 μ) (hI : MemLp I 4 μ)
    (hO : MemLp O 4 μ) (hZ : MemLp Z 4 μ)
    (hi : IndepFun (fun ω => (G ω,I ω)) Z μ)
    (ho : IndepFun G (fun ω => (O ω,Z ω)) μ) (hz : (∫ ω, Z ω ∂μ) = 0) :
    covariance G ((I+O+Z)^2) μ = covariance G ((I+O)^2) μ := by
  have := holder_four
  let U := (O+Z)^2 - O^2
  have hu : MemLp U 2 μ := by
    unfold U
    rw [sq,sq]
    exact ((hO.add hZ).mul (hO.add hZ)).sub (hO.mul hO)
  have hu' : IndepFun G U μ := ho.comp measurable_id
    (show Measurable (fun p : ℝ × ℝ => (p.1+p.2)^2 - p.1^2) by fun_prop)
  have h₁ : MemLp ((I+O)^2) 2 μ := by rw [sq]; exact (hI.add hO).mul (hI.add hO)
  have h₂ : MemLp (I*Z) 2 μ := hI.mul hZ
  have he : (I+O+Z)^2 = (I+O)^2 + (I*Z + I*Z) + U := by
    unfold U
    ring
  rw [he,covariance_add_right hG (h₁.add (h₂.add h₂)) hu,
    covariance_add_right hG h₁ (h₂.add h₂),covariance_add_right hG h₂ h₂,
    centered_product hG hI hZ hi hz,hu'.covariance_eq_zero hG hu]
  ring

theorem covariance_outer (hG : MemLp G 2 μ) (hI : MemLp I 4 μ) (hZ : MemLp Z 4 μ)
    (hi : IndepFun (fun ω => (G ω,I ω)) Z μ) (hz : (∫ ω, Z ω ∂μ) = 0) :
    covariance G ((I+Z)^2) μ = covariance G (I^2) μ := by
  have ho : IndepFun G (fun ω => ((0 : ℝ),Z ω)) μ :=
    hi.comp measurable_fst (measurable_const.prodMk measurable_id)
  have h : MemLp (0 : Ω → ℝ) 4 μ := memLp_const (0 : ℝ)
  simpa only [add_zero] using covariance_ends hG hI h hZ hi ho hz

end Response

end
end KPZ
