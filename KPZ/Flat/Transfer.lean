module

public import KPZ.Flat.Continuity
public import KPZ.Spatial.Theorem

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time}
    {V : ℝ≥0} {μ : ProbabilityMeasure ℝ} {a : ℝ}

def reverse (τ : Time) (F : Passage) :=
  shiftField 0 (-τ.val) (Laws.reverseField F)

theorem reverse_law (h : Laws.Limit P) (τ : Time) :
    MeasurePreserving (reverse τ) (P : Measure Passage) P :=
  (h.translations 0 (-τ.val)).comp h.reversal

theorem terminal_reverse (τ : Time) (F : Passage) (x : ℝ) :
    Free.terminal (Slabs.dilate τ (reverse τ F)) x = offer τ (0,F) 0 x := by
  simp [Free.terminal,Slabs.dilate,Slabs.stretch,reverse,shiftField,Laws.reverseField,
    Laws.invert,fieldAt,offer]

theorem output_maximum (h : Normalized σ P) (τ : Time) :
    IdentDistrib (output τ 0) (Slabs.maximum τ) (P : Measure Passage) (P : Measure Passage) := by
  obtain ⟨η,hη,hc⟩ := h.coercivity
  have he : output τ 0 =ᵐ[(P : Measure Passage)] Slabs.maximum τ ∘ reverse τ := by
    filter_upwards [h.field.reversal.quasiMeasurePreserving.ae hc] with F hF
    obtain ⟨⟨x,hx⟩,hm⟩ := maximizing hF hη sublinear_zero τ
    exact (Free.maximum_eq (F := Slabs.dilate τ (reverse τ F)) (x := x)
      (fun y => (terminal_reverse τ F y).trans_le (hm (mem_range_self y)))
      ((terminal_reverse τ F x).trans hx)).symm
  have hr := reverse_law h.field τ
  refine (IdentDistrib.of_ae_eq (measurable_output _ _).aemeasurable he).trans
    ⟨((Slabs.measurable_maximum τ).comp hr.measurable).aemeasurable,
      (Slabs.measurable_maximum τ).aemeasurable,?_⟩
  rw [← Measure.map_map (Slabs.measurable_maximum τ) hr.measurable,hr.map_eq]

theorem Agreement.maximum (ha : Agreement σ P Q τ)
    (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : ∀ᵐ f ∂(σ : Measure Line), Sublinear f) :
    IdentDistrib (Slabs.maximum τ) (Slabs.maximum τ) (P : Measure Passage) (Q : Measure Passage) :=
  (output_maximum hp τ).symm.trans ((ha.at_zero hp hq hs).trans (output_maximum hq τ))

theorem transfer (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : ∀ᵐ f ∂(σ : Measure Line), Sublinear f)
    (ha : ∀ τ, Agreement σ P Q τ) (hr : Slabs.Realizes Q μ a) :
    Slabs.Realizes P μ a :=
  fun T hT => ((ha ⟨T,hT⟩).maximum hp hq hs).trans (hr T hT)

theorem zoom_sublinear (hV : 0 < V) (hs : ∀ᵐ f ∂(σ : Measure Line), Sublinear f) :
    ∀ᵐ f ∂(zoomLineLaw V σ : Measure Line), Sublinear f := by
  have hl := ell_pos hV
  have he : ∀ᵐ f ∂(σ : Measure Line), Sublinear (zoom V f) := by
    filter_upwards [hs] with f hf
    intro ε hε
    obtain ⟨B,hB,hb⟩ := hf (ε*ell V) (by positivity)
    refine ⟨(ell V^2)⁻¹*B,by positivity,fun x => ?_⟩
    rw [zoom_apply,abs_mul,abs_of_pos (by positivity : 0 < (ell V^2)⁻¹)]
    apply le_trans (mul_le_mul_of_nonneg_left (hb (ell V*x)) (by positivity))
    rw [abs_mul,abs_of_pos hl]
    exact le_of_eq (by field_simp)
  rw [← (zoom_map V σ).map_eq,(zoom_embedding hV).ae_map_iff]
  exact he

end
end KPZ.Flat
