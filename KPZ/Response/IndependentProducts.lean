module

public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

private theorem exchange_products (μ : Measure A) (ν : Measure B) (κ : Measure C) (ρ : Measure D)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ] [IsFiniteMeasure ρ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (κ.prod ρ)) ((μ.prod κ).prod (ν.prod ρ)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (κ.prod ρ)
  have hs : MeasurePreserving Prod.swap (ν.prod κ) (κ.prod ν) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h₂ := (measurePreserving_prodAssoc ν κ ρ).symm MeasurableEquiv.prodAssoc
  have h₃ := hs.prod (MeasurePreserving.id ρ)
  have h₄ := measurePreserving_prodAssoc κ ν ρ
  have h₅ := (measurePreserving_prodAssoc μ κ (ν.prod ρ)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (((MeasurePreserving.id μ).prod (h₄.comp (h₃.comp h₂))).comp h₁)

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : Ω → A} {Y : Ω → B} {U : Λ → C} {V : Λ → D}

theorem independent_products (h : IndepFun X Y μ) (h' : IndepFun U V ν)
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) (hV : Measurable V) :
    IndepFun (Prod.map X U) (Prod.map Y V) (μ.prod ν) := by
  have h₁ : MeasurePreserving (fun ω => (X ω,Y ω)) μ ((μ.map X).prod (μ.map Y)) :=
    ⟨hX.prodMk hY,h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable⟩
  have h₂ : MeasurePreserving (fun l => (U l,V l)) ν ((ν.map U).prod (ν.map V)) :=
    ⟨hU.prodMk hV,h'.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable⟩
  have ht := (exchange_products _ _ _ _).comp (h₁.prod h₂)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMap hU).aemeasurable
    (hY.prodMap hV).aemeasurable,← Measure.map_prod_map _ _ hX hU,
    ← Measure.map_prod_map _ _ hY hV]
  exact ht.map_eq

end Response

end
end KPZ
