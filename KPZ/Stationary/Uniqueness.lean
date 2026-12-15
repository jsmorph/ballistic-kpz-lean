module

public import KPZ.Stationary.Identify

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

theorem unique (hn : Normalized σ Q) (hs : Flat.Growth σ)
    (hg : ∀ᵐ f ∂(ρ : Measure Line), Sublinear (f - linearDrift b))
    (hi : ∀ τ : Time, MeasurePreserving (Profiles.update τ) (ρ.prod Q : Measure Pair) ρ) :
    MeasurePreserving (fun f => f - linearDrift b) (ρ : Measure Line) σ := by
  let ν := ρ.map (fun f => f - linearDrift b)
  have h₁ : MeasurePreserving (fun f => f - linearDrift b) (ρ : Measure Line) ν :=
    ⟨measurable_id.sub measurable_const,by unfold ν;rw [ProbabilityMeasure.toMeasure_map]⟩
  have h₂ : MeasurePreserving (fun f => f + linearDrift b) (ν : Measure Line) ρ := by
    refine ⟨measurable_id.add measurable_const,?_⟩
    rw [← h₁.map_eq,Measure.map_map
      (show Measurable (fun f => f + linearDrift b) from measurable_id.add measurable_const) h₁.measurable]
    simp [Function.comp_def]
  have hr : Flat.Growth ν := by
    filter_upwards [h₂.quasiMeasurePreserving.ae hg] with f hf
    simpa using hf
  have h₃ : Invariant ν Q b := fun τ =>
    (h₁.comp (hi τ)).comp (h₂.prod (MeasurePreserving.id _))
  have he := invariant_unique hn hs hr h₃
  rw [← he]
  exact h₁

end
end KPZ.Stationary
