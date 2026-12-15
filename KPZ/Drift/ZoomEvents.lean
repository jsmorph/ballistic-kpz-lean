module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
open Intrinsic
variable {F : Passage} {s t : ℝ}

theorem zoom_embedding (hV : 0 < V) : MeasurableEmbedding (zoom V) := by
  have he := ell_pos hV
  apply (continuous_zoom V).measurableEmbedding
  intro f g h
  ext x
  have hx := DFunLike.congr_fun h (x/ell V)
  rw [zoom_apply,zoom_apply,mul_div_cancel₀ _ he.ne'] at hx
  exact mul_left_cancel₀ (by positivity) hx

theorem zoomField_embedding (hV : 0 < V) : MeasurableEmbedding (zoomField V) := by
  have he := ell_pos hV
  apply (continuous_zoomField V).measurableEmbedding
  intro F G h
  ext z
  obtain ⟨⟨x,s,y,t⟩,hst⟩ := z
  have hx : fieldAt (zoomField V F) s t hst (x/ell V) (y/ell V) =
      fieldAt (zoomField V G) s t hst (x/ell V) (y/ell V) := by rw [h]
  rw [zoom_fieldAt,zoom_fieldAt,mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ he.ne'] at hx
  exact mul_left_cancel₀ (by positivity) hx

theorem zoomPair_embedding (hV : 0 < V) : MeasurableEmbedding (zoomPair V) :=
  (zoom_embedding hV).prodMap (zoomField_embedding hV)

theorem push_except {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {P : Ω → Prop} {Q : Ξ → Prop} {f : Ω → Ξ}
    [IsProbabilityMeasure μ] (h : Except μ C P) (hm : MeasurePreserving f μ ν)
    (he : MeasurableEmbedding f) (hi : ∀ x, P x → Q (f x)) : Except ν C Q := by
  rw [Comparison.Endpoint.Except,measureReal_def,← hm.map_eq,he.map_apply]
  exact h.imp (Q := fun x => Q (f x)) hi

theorem all_except {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : ι → Ω → Prop}
    [IsProbabilityMeasure μ] {S : Finset ι} (h : ∀ i ∈ S, Except μ C (P i)) :
    Except μ (S.card*C) (fun x => ∀ i ∈ S, P i x) := by
  unfold Comparison.Endpoint.Except at *
  trans ∑ _i ∈ S, C
  · apply le_trans _ (Finset.sum_le_sum h)
    apply le_trans _ (measureReal_biUnion_finset_le S (fun i => {x | ¬ P i x}))
    exact measureReal_mono (by intro ω; simp) (measure_ne_top _ _)
  rw [Finset.sum_const,nsmul_eq_mul]

end
end KPZ.Drift
