module

public import KPZ.Response.Condition

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {f : X → Z} {g : Y → Z}

theorem match_observations (hf : Measurable f) (hg : Measurable g) (he : μ.map f = ν.map g) :
    ∃ P : ProbabilityMeasure (X × Y), MeasurePreserving Prod.fst (P : Measure (X × Y)) μ ∧
      MeasurePreserving Prod.snd (P : Measure (X × Y)) ν ∧
      ∀ᵐ p ∂(P : Measure (X × Y)), f p.1 = g p.2 := by
  let ρ := ν.map (fun y => (g y,y))
  obtain ⟨F,hF⟩ := Response.Transport.realization ρ
  have hi : ρ.fst = μ.map f := (Measure.fst_map_prodMk hg measurable_id).trans he.symm
  rw [hi] at hF
  let μ₀ := μ.prod (volume : Measure unitInterval)
  let H (v : X × unitInterval) := (v.1,F (f v.1,v.2))
  have h₀ : MeasurePreserving f μ (μ.map f) := ⟨hf,rfl⟩
  have h₁ : MeasurePreserving (fun v : X × unitInterval => (f v.1,(H v).2)) μ₀ ρ :=
    hF.comp (h₀.prod (MeasurePreserving.id _))
  have hm : Measurable H := measurable_fst.prodMk h₁.measurable.snd
  have h₂ : MeasurePreserving Prod.snd ρ ν := by
    refine ⟨measurable_snd,?_⟩
    exact (Measure.snd_map_prodMk hg measurable_id).trans Measure.map_id
  have hp : IsProbabilityMeasure (μ₀.map H) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨⟨μ₀.map H,hp⟩,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · change (μ₀.map H).map Prod.fst = _
    rw [Measure.map_map measurable_fst hm]
    exact (measurePreserving_fst (μ := μ) (ν := (volume : Measure unitInterval))).map_eq
  · change (μ₀.map H).map Prod.snd = _
    rw [Measure.map_map measurable_snd hm]
    exact (h₂.comp h₁).map_eq
  have ha : ∀ᵐ p ∂ρ, p.1 = g p.2 := by
    exact (ae_map_iff (hg.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hg.comp measurable_snd))).mpr
        (ae_of_all _ fun _ => rfl)
  exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun
    (hf.comp measurable_fst) (hg.comp measurable_snd))).mpr (h₁.quasiMeasurePreserving.ae ha)

end
end KPZ.ReferenceSpatial
