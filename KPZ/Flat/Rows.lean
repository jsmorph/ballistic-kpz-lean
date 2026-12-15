module

public import KPZ.Flat.Sources

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {F : Passage}
variable {ι : Type} [Fintype ι] {z d : ι → ℝ}

def row (τ : Time) := column τ ∘ reverse τ

theorem row_apply (τ : Time) (F : Passage) (y : ℝ) :
    row τ F y = fieldAt F 0 τ.val τ.property 0 y := by
  simp [row,column_apply,reverse,shiftField,Laws.reverseField,Laws.invert,fieldAt]

@[fun_prop] theorem continuous_row (τ : Time) : Continuous (row τ) := by
  apply (continuous_column τ).comp
  unfold reverse shiftField
  exact (ContinuousMap.continuous_precomp _).comp Spatial.continuous_reverseField

theorem row_eq_column (hp : Laws.Limit P) (τ : Time) :
    (P : Measure Passage).map (row τ) = (P : Measure Passage).map (column τ) := by
  have ht := reverse_law hp τ
  rw [row,← Measure.map_map (continuous_column τ).measurable ht.measurable,ht.map_eq]

theorem Agreement.row_law (ha : Agreement σ P Q τ) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Growth σ) :
    IdentDistrib (row τ) (row τ) (P : Measure Passage) (Q : Measure Passage) := by
  have hm := (continuous_row τ).measurable
  refine ⟨hm.aemeasurable,hm.aemeasurable,?_⟩
  rw [row_eq_column hp.field,row_eq_column hq.field]
  exact (ha.column_law hp hq hs).map_eq

def fromPoint (τ : Time) (s x : ℝ) := row τ ∘ shiftField x s

theorem fromPoint_apply (τ : Time) (s x : ℝ) (F : Passage) (y : ℝ) :
    fromPoint τ s x F y =
      fieldAt F s (s+τ.val) (lt_add_of_pos_right _ τ.property) x (x+y) := by
  unfold fromPoint
  rw [Function.comp_apply,row_apply]
  simp [shiftField,fieldAt,add_comm]

@[fun_prop] theorem continuous_fromPoint (τ : Time) (s x : ℝ) :
    Continuous (fromPoint τ s x) := by
  apply (continuous_row τ).comp
  unfold shiftField
  exact ContinuousMap.continuous_precomp _

theorem Agreement.from_point (ha : Agreement σ P Q τ) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Growth σ) (s x : ℝ) :
    IdentDistrib (fromPoint τ s x) (row τ) (P : Measure Passage) (Q : Measure Passage) := by
  have ht := hp.field.translations x s
  refine ⟨(continuous_fromPoint τ s x).measurable.aemeasurable,
    (continuous_row τ).measurable.aemeasurable,?_⟩
  rw [fromPoint,← Measure.map_map (continuous_row τ).measurable ht.measurable,ht.map_eq]
  exact (ha.row_law hp hq hs).map_eq

end
end KPZ.Flat
