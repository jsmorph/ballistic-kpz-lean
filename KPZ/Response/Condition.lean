module

public import KPZ.Response.HarrisLimit
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Transport

open ProbabilityTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Disintegrate a coupling, leaving its first input fixed. -/
theorem realization [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y))
    [IsFiniteMeasure ρ] : ∃ g : X × unitInterval → Y,
    MeasurePreserving (fun p => (p.1,g p)) (ρ.fst.prod volume) ρ := by
  obtain ⟨f,hf,he⟩ := ρ.condKernel.exists_measurable_map_eq_unitInterval
  have hm := measurable_fst.prodMk hf
  refine ⟨Function.uncurry f,hm,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  conv_rhs => rw [← ρ.disintegrate ρ.condKernel,Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  rw [← he x,Measure.map_apply (show Measurable (f x) from hf.comp measurable_prodMk_left)
    (hs.preimage measurable_prodMk_left)]
  rfl

theorem Associated.sample {ι : Type} [Countable ι] [TopologicalSpace X] [PolishSpace X]
    [BorelSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : ι → X → ℕ} {A : Set X} (h : Associated μ f) (hf : ∀ i, Continuous (f i))
    (hm : MeasurableSet A) (ha : Increasing μ f A) (hp : μ A ≠ 0) :
    ∃ g : X × unitInterval → X,
      MeasurePreserving g (μ.prod volume) (ProbabilityTheory.cond μ A) ∧
      ∀ᵐ p ∂μ.prod (volume : Measure unitInterval), ∀ i, f i p.1 ≤ f i (g p) := by
  obtain ⟨ρ,⟨hl,hr⟩,he⟩ := (h.conditional hf hm ha hp).couple hf
  obtain ⟨g,hg⟩ := realization (ρ : Measure (X × X))
  rw [hl] at hg
  have hs : MeasurePreserving Prod.snd (ρ : Measure (X × X)) (ProbabilityTheory.cond μ A) :=
    ⟨measurable_snd,hr⟩
  exact ⟨g,hs.comp hg,hg.quasiMeasurePreserving.ae he⟩

end Transport

end Response

end
end KPZ
