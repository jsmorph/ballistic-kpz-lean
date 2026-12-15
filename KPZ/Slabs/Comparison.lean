module

public import KPZ.Slabs.Limit
public import KPZ.Calibration.Identification

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {ν : FieldLaw} {μ : ProbabilityMeasure ℝ} {a : ℝ} {r : ℕ → ℝ≥0}

def Realizes (ν : FieldLaw) (μ : ProbabilityMeasure ℝ) (a : ℝ) : Prop :=
  ∀ T : ℝ≥0, ∀ hT : 0 < T, IdentDistrib (maximum ⟨T,hT⟩) (fun x => a*cubeScale T*x)
    (ν : Measure Passage) (μ : Measure ℝ)

/-- A common scale for the flat maximum at every duration of one limiting kernel.
The scale can vary with the subsequence. -/
def FlatComparison (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ ν : FieldLaw,
    Tendsto (fun j => fieldLaw (k j)) atTop (𝓝 ν) → ∃ a : ℝ, 0 < a ∧ Realizes ν μ a

theorem Realizes.transfer (h : Realizes ν μ a) (hr : Tendsto r atTop atTop)
    (hf : Tendsto (fun j => fieldLaw (index (r j))) atTop (𝓝 ν)) :
    SlabLimit (μ : Measure ℝ) r a := by
  intro T hT
  have hw := limit hT hr hf
  have hi := h T hT
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hw.forall_aemeasurable
    hi.aemeasurable_snd).mpr
  intro f
  have he := (hi.comp f.continuous.measurable).integral_eq
  simp only [Function.comp_apply] at he
  rw [← he]
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hw.forall_aemeasurable
    hi.aemeasurable_fst).mp hw f

theorem FlatComparison.subsequence (h : FlatComparison μ) : SubsequenceLimits (μ : Measure ℝ) := by
  intro r hr
  obtain ⟨ν,k,hk,hf,_⟩ := Laws.pressure_fields.subsequence (index_large.comp hr)
  have hm := hr.comp hk.tendsto_atTop
  obtain ⟨a,ha,he⟩ := h (fun j => index (r (k j))) (index_large.comp hm) ν hf
  exact ⟨k,hk,a,ha,he.transfer hm hf⟩

end
end KPZ.Slabs
