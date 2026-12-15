module

public import KPZ.Horizon.Law

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

variable {σ : LineLaw} {Q : FieldLaw} {a b : ℝ}

theorem stationary (hn : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : Approximation Q) (hab : a < b) (τ : Time) :
    IdentDistrib (advance τ a b) (pair a b) ((σ.prod σ).prod Q : Measure Source)
      (σ.prod σ : Measure (Line × Line)) := by
  obtain ⟨γ,κ,h⟩ := ha τ
  obtain ⟨N,hN,he⟩ := world_limits h hn hs hab
  have hp := source_law h σ
  have hf : MeasurePreserving (Prod.fst ∘ source) (world σ γ) (σ.prod σ : Measure (Line × Line)) :=
    measurePreserving_fst.comp hp
  have h₁ := tendstoInDistribution_of_ae_tendsto (l := atTop) (μ' := world σ γ)
    (fun j => ((measurable_finish τ (N j)).comp (measurable_lattice a b (N j))).aemeasurable)
    ((readBoth_embedding.measurable.comp ((measurable_advance τ a b).comp hp.measurable)).aemeasurable)
    (he.mono fun _ hu => hu.2)
  have h₂ := tendstoInDistribution_of_ae_tendsto (l := atTop) (μ' := world σ γ)
    (fun j => ((measurable_start (N j)).comp (measurable_lattice a b (N j))).aemeasurable)
    ((readBoth_embedding.measurable.comp ((measurable_pair a b).comp hf.measurable)).aemeasurable)
    (he.mono fun _ hu => hu.1)
  have ht := tendsto_nhds_unique_of_eventuallyEq h₁.tendsto h₂.tendsto (by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with j hj
    have hm := lattice_law h hn.brownian a b hj
    apply Subtype.ext
    exact (Measure.map_map (measurable_finish τ _) hm.measurable).symm.trans (by
      rw [hm.map_eq,(finish_law τ _ _ _).map_eq,← hm.map_eq]
      exact Measure.map_map (measurable_start _) hm.measurable))
  have hu := congrArg Subtype.val ht
  change (world σ γ).map (readBoth ∘ (advance τ a b ∘ source)) =
    (world σ γ).map (readBoth ∘ (pair a b ∘ (Prod.fst ∘ source))) at hu
  rw [← Measure.map_map readBoth_embedding.measurable ((measurable_advance τ a b).comp hp.measurable),
      ← Measure.map_map readBoth_embedding.measurable ((measurable_pair a b).comp hf.measurable),
      ← Measure.map_map (measurable_advance τ a b) hp.measurable,hp.map_eq,
      ← Measure.map_map (measurable_pair a b) hf.measurable,hf.map_eq] at hu
  exact ⟨(measurable_advance τ a b).aemeasurable,(measurable_pair a b).aemeasurable,
    readBoth_embedding.map_injective hu⟩

end
end KPZ.Horizon
