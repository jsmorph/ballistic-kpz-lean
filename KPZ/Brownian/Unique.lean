module

public import KPZ.Jump.Force.Translation

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Flat

variable {σ σ' : LineLaw} {V : ℝ≥0}

theorem Law.form_law (h : Law σ V) (h' : Law σ' V)
    (s : Finset ℚ) (L : StrongDual ℝ (s → ℝ)) :
    (σ : Measure Line).map (form s L) = (σ' : Measure Line).map (form s L) := by
  have he {ν : LineLaw} (ht : Law ν V) :
      (ν : Measure Line).map (form s L) =
        gaussianReal 0 (variance (form s L) (ν : Measure Line)).toNNReal := by
    obtain ⟨v,hv⟩ := form_gaussian ht s L
    rw [← variance_id_map (measurable_form s L).aemeasurable,hv,variance_id_gaussianReal]
    simp
  rw [he h,he h']
  obtain ⟨d,hd⟩ := Jump.Force.representation s L
  have hi : form s L = ∑ i : s, fun f => d i * f (i.val:ℝ) := hd id
  rw [hi,Jump.Force.linear_variance σ σ' d (fun i => Drift.finite h (i.val:ℝ))
    (fun i => Drift.finite h' (i.val:ℝ)) (fun i j => (h.cov _ _).trans (h'.cov _ _).symm)]

theorem Law.unique (h : Law σ V) (h' : Law σ' V) : σ = σ' := by
  refine ProbabilityMeasure.toMeasure_injective (determine readLine_embedding ?_)
  intro s L
  have he := congrArg (fun μ : Measure ℝ => ∫ x, phase x ∂μ) (h.form_law h' s L)
  rw [integral_map (measurable_form _ _).aemeasurable continuous_phase.aestronglyMeasurable,
    integral_map (measurable_form _ _).aemeasurable continuous_phase.aestronglyMeasurable] at he
  exact he

end
end KPZ.Brownian
