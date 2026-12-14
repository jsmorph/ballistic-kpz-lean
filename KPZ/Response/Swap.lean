module

public import KPZ.Response.Sampling
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Trials

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {H W : Ω → ℝ}

/-- The weighted measure in (plex-measure). -/
def weighted (μ : Measure Ω) (W : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (W ω))

theorem weighted_real (hW : Integrable W μ) (hw : 0 ≤ᵐ[μ] W)
    {S : Set Ω} (hS : MeasurableSet S) :
    (weighted μ W).real S = ∫ ω in S, W ω ∂μ := by
  rw [Measure.real_def,weighted,withDensity_apply _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hw) hW.integrableOn.1).symm

theorem weighted_finite (hW : Integrable W μ) (hw : 0 ≤ᵐ[μ] W) :
    IsFiniteMeasure (weighted μ W) := by
  constructor
  rw [weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hW hw]
  exact ENNReal.ofReal_lt_top

private theorem antisymmetric {σ : Ω → Ω} {S : Set Ω} (hS : MeasurableSet S)
    (hH : Integrable H μ) (hσ : MeasurePreserving σ μ μ)
    (hs : ∀ᵐ ω ∂μ, (σ ω ∈ S ↔ ω ∈ S) ∧ (ω ∈ S → H (σ ω) = -H ω)) :
    ∫ ω in S, H ω ∂μ = 0 := by
  let F := S.indicator H
  have hm : AEStronglyMeasurable F (μ.map σ) := by
    rw [hσ.map_eq]
    exact (hH.indicator hS).1
  have h : (∫ ω, F ω ∂μ) = -(∫ ω, F ω ∂μ) := by
    calc
      _ = ∫ ω, F (σ ω) ∂μ := by
        simpa only [hσ.map_eq] using integral_map hσ.measurable.aemeasurable hm
      _ = ∫ ω, -F ω ∂μ := by
        refine integral_congr_ae (hs.mono fun ω hω => ?_)
        by_cases hw : ω ∈ S
        · simpa [F,hw,hω.1] using hω.2 hw
        · simp [F,hw,hω.1]
      _ = _ := integral_neg F
  rw [← integral_indicator hS]
  change ∫ ω, F ω ∂μ = 0
  linarith

variable {ι : Type} [Fintype ι] [LinearOrder ι] {G : ι → Set Ω}

/-- A swap at index i preserves the current and preceding success tests.
On success it reverses the sign of H. -/
def Swaps (μ : Measure Ω) (G : ι → Set Ω) (H : Ω → ℝ) : Prop :=
  ∀ i, ∃ σ : Ω → Ω, MeasurePreserving σ μ μ ∧
    ∀ᵐ ω ∂μ, (∀ j ≤ i, σ ω ∈ G j ↔ ω ∈ G j) ∧ (ω ∈ G i → H (σ ω) = -H ω)

theorem cancel (hG : ∀ i, MeasurableSet (G i)) (hs : Swaps μ G H)
    (hH : Integrable H μ) :
    ∫ ω, H ω ∂μ = ∫ ω in failure G, H ω ∂μ := by
  have hzero (i : ι) : ∫ ω in first G i, H ω ∂μ = 0 := by
    obtain ⟨σ,hσ,h⟩ := hs i
    apply antisymmetric (measurable_first hG i) hH hσ
    refine h.mono fun ω hω => ⟨?_,fun h => hω.2 h.1⟩
    constructor
    · exact fun h => ⟨(hω.1 i le_rfl).mp h.1,
        fun j hj h' => h.2 j hj ((hω.1 j hj.le).mpr h')⟩
    · exact fun h => ⟨(hω.1 i le_rfl).mpr h.1,
        fun j hj h' => h.2 j hj ((hω.1 j hj.le).mp h')⟩
  rw [failure_eq,setIntegral_compl (MeasurableSet.iUnion (measurable_first hG)) hH,
    integral_iUnion_fintype (measurable_first hG) first_disjoint (fun _ => hH.integrableOn)]
  simp [hzero]

theorem swap_bound (hG : ∀ i, MeasurableSet (G i)) (hs : Swaps μ G H)
    (hH : Integrable H μ) (hW : Integrable W μ) (hb : ∀ᵐ ω ∂μ, |H ω| ≤ W ω) :
    |∫ ω, H ω ∂μ| ≤ (weighted μ W).real (failure G) := by
  have hw : 0 ≤ᵐ[μ] W := hb.mono fun _ h => (abs_nonneg _).trans h
  have hm : MeasurableSet (failure G) := by
    rw [failure_eq]
    exact (MeasurableSet.iUnion (measurable_first hG)).compl
  rw [cancel hG hs hH,weighted_real hW hw hm,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm H).trans ?_
  exact integral_mono_ae hH.norm.integrableOn hW.integrableOn
    (ae_restrict_of_ae (hb.mono fun _ h => by simpa only [Real.norm_eq_abs] using h))

end Trials

end Response

end
end KPZ
