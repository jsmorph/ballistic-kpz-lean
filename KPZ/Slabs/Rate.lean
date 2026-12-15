module

public import KPZ.Slabs.Pressure

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {ν : FieldLaw} {μ : ProbabilityMeasure ℝ} {a : ℝ} {k : ℕ → ℕ}
  {D : ℝ≥0}

theorem Realizes.rate (h : Realizes ν μ a) (ha : 0 < a)
    (hk : Tendsto k atTop atTop) (hf : Tendsto (fun j => fieldLaw (k j)) atTop (𝓝 ν))
    (hμ : GOERightTail (μ : Measure ℝ)) (he : a^3 = (D:ℝ)^2/16) :
    (D:ℝ) = 4*√3 := by
  rw [h.coefficient ha hk hf hμ,cubeScale_cube] at he
  apply (sq_eq_sq₀ D.coe_nonneg (by positivity : (0:ℝ) ≤ 4*√3)).mp
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num at he
  linarith

def ComparisonRate (μ : ProbabilityMeasure ℝ) (D : ℝ≥0) : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ ν : FieldLaw,
    Tendsto (fun j => fieldLaw (k j)) atTop (𝓝 ν) →
    ∃ a : ℝ, 0 < a ∧ Realizes ν μ a ∧ a^3 = (D:ℝ)^2/16

theorem ComparisonRate.standard (h : ComparisonRate μ D) (hμ : GOERightTail (μ : Measure ℝ)) :
    StandardLaw μ ∧ (D:ℝ) = 4*√3 := by
  constructor
  · apply FlatComparison.standard _ hμ
    intro k hk ν hf
    obtain ⟨a,ha,he,_⟩ := h k hk ν hf
    exact ⟨a,ha,he⟩
  obtain ⟨ν,k,hk,hf,_⟩ := Laws.pressure_fields.subsequence (m:=id) tendsto_id
  obtain ⟨a,ha,he,hd⟩ := h k hk.tendsto_atTop ν hf
  exact he.rate ha hk.tendsto_atTop hf hμ hd

end
end KPZ.Slabs
