module

public import KPZ.Reconstruction.Isolate

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

open KPZDirectedLandscape.FieldProbability

abbrev Sheet := C(ℝ × ℝ,ℝ)

def sheet (s t : ℝ) (h : s < t) (F : Passage) : Sheet :=
  ⟨fun z => fieldAt F s t h z.1 z.2,by unfold fieldAt; fun_prop⟩

@[fun_prop] theorem measurable_sheet (s t : ℝ) (h : s < t) : Measurable (sheet s t h) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem Agreement.sheet_law (ha : Agreement σ P Q) (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) {s t : ℝ} (hst : s < t) :
    (P : Measure Passage).map (sheet s t hst) = (Q : Measure Passage).map (sheet s t hst) := by
  let τ : Time := ⟨t-s,sub_pos.mpr hst⟩
  have he : sheet s t hst = sheet 0 τ.val τ.property ∘ shiftField 0 s := by
    ext F z
    simp [sheet,fieldAt,shiftField,τ]
  have hm := measurable_sheet 0 τ.val τ.property
  have h₁ := hp.field.translations 0 s
  have h₂ := hq.field.translations 0 s
  rw [he,← Measure.map_map hm h₁.measurable,← Measure.map_map hm h₂.measurable,
    h₁.map_eq,h₂.map_eq]
  rw [← ProbabilityMeasure.toMeasure_map,← ProbabilityMeasure.toMeasure_map]
  apply congrArg (fun μ : ProbabilityMeasure Sheet => (μ : Measure Sheet))
  apply eq_of_fieldMarginal_eq_on_dense dense_univ
  intro m z
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_fieldMarginal,toMeasure_fieldMarginal,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,Measure.map_map (measurable_fieldMarginal_eval _) hm,
    Measure.map_map (measurable_fieldMarginal_eval _) hm]
  exact (ha.points hp hq hs τ (fun i => (z i).val.1) (fun i => (z i).val.2)).map_eq

variable {ι : Type} [Fintype ι] {s t : ι → ℝ}

theorem independent (hp : slab_independent P) (hst : ∀ i, s i < t i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))) :
    iIndepFun (fun i => sheet (s i) (t i) (hst i)) (P : Measure Passage) := by
  let e := Fintype.equivFin ι
  let g (i : ι) : C(ℝ × ℝ,SlabPoints (s i) (t i)) :=
    ⟨fun z => ⟨⟨(z.1,s i,z.2,t i),hst i⟩,le_rfl,le_rfl⟩,by fun_prop⟩
  have h := hp _ (s ∘ e.symm) (t ∘ e.symm) (fun i => hst (e.symm i))
    (fun _ _ hij => hd (e.symm.injective.ne hij))
  have hi : iIndepFun (fun i => sheet (s (e.symm i)) (t (e.symm i)) (hst (e.symm i)))
      (P : Measure Passage) := h.comp (fun i f => f.comp (g (e.symm i)))
    (fun _ => (ContinuousMap.continuous_precomp _).measurable)
  have he : (fun i => sheet (s (e.symm (e i))) (t (e.symm (e i))) (hst (e.symm (e i)))) =
      (fun i => sheet (s i) (t i) (hst i)) := by
    funext i
    rw [Equiv.symm_apply_apply]
  rw [← he]
  exact hi.precomp e.injective

theorem Agreement.sheets (ha : Agreement σ P Q) (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) (hst : ∀ i, s i < t i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j)))) :
    (P : Measure Passage).map (fun F i => sheet (s i) (t i) (hst i) F) =
    (Q : Measure Passage).map (fun F i => sheet (s i) (t i) (hst i) F) := by
  have he (R : FieldLaw) (h : slab_independent R) :=
    (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_sheet (s i) (t i) (hst i)).aemeasurable)).mp (independent h hst hd)
  rw [he P hp.field.slabs,he Q hq.field.slabs]
  congr 1
  exact funext fun i => ha.sheet_law hp hq hs (hst i)

end
end KPZ.Reconstruction
