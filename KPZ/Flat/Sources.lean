module

public import KPZ.Flat.PeakLimit
public import KPZ.Brownian.Boxes
public import KPZ.Flat.Comparison

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {F : Passage}
variable {ι : Type} [Fintype ι] {z d : ι → ℝ}

theorem Agreement.sources [Nonempty ι] (ha : Agreement σ P Q τ)
    (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Growth σ)
    (hz : Function.Injective z) (d : ι → ℝ) :
    IdentDistrib (Tents.maximum τ z d) (Tents.maximum τ z d)
      (P : Measure Passage) (Q : Measure Passage) := by
  obtain ⟨f,hf⟩ := Tents.choose_inputs hp.brownian hs z d ha.conditional
  have ht := Tents.limit hp hz (fun n => (hf n).1) (fun n => (hf n).2.1) τ
  have hu := Tents.limit hq hz (fun n => (hf n).1) (fun n => (hf n).2.1) τ
  have he := tendsto_nhds_unique_of_eventuallyEq ht.tendsto hu.tendsto
    (Eventually.of_forall fun n => Subtype.ext
      ((hf n).2.2.comp (u := fun x => x - Tents.offset z d n) (by fun_prop)).map_eq)
  exact ⟨(Tents.measurable_maximum _ _ _).aemeasurable,
    (Tents.measurable_maximum _ _ _).aemeasurable,congrArg ProbabilityMeasure.toMeasure he⟩

def column (τ : Time) (F : Passage) : Line :=
  ⟨offer τ (0,F) 0, by fun_prop⟩

theorem column_apply (τ : Time) (F : Passage) (x : ℝ) :
    column τ F x = fieldAt F 0 τ.val τ.property x 0 := by
  simp [column,offer]

@[fun_prop] theorem continuous_column (τ : Time) : Continuous (column τ) := by
  unfold column
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Passage × ℝ => offer τ (0,p.1) 0 p.2)
  fun_prop

theorem maximum_event [Nonempty ι] (τ : Time) (z v : ι → ℝ) :
    (fun F i => column τ F (z i)) ⁻¹' Iic v =
      Tents.maximum τ z (-v) ⁻¹' Iic 0 := by
  ext F
  change (∀ i, offer τ (0,F) 0 (z i) ≤ v i) ↔
    Finset.univ.sup' Finset.univ_nonempty (fun i => -v i + offer τ (0,F) 0 (z i)) ≤ 0
  simp only [Finset.sup'_le_iff,Finset.mem_univ,true_implies]
  exact forall_congr' fun i => by constructor <;> intro h <;> linarith

theorem Agreement.sites (ha : Agreement σ P Q τ) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Growth σ) (hz : Function.Injective z) :
    (P : Measure Passage).map (fun F i => column τ F (z i)) =
      (Q : Measure Passage).map (fun F i => column τ F (z i)) := by
  have hm : Measurable (fun F i => column τ F (z i)) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp
      (continuous_column τ).measurable
  apply Brownian.boxes_ext
  intro v
  rw [Measure.map_apply hm measurableSet_Iic,Measure.map_apply hm measurableSet_Iic]
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have he : (fun F i => column τ F (z i)) ⁻¹' Iic v = univ :=
      eq_univ_of_forall fun _ i => (hi.false i).elim
    rw [he,measure_univ,measure_univ]
  | inr hi =>
    have h := (ha.sources hp hq hs hz (-v)).map_eq
    have ht := Tents.measurable_maximum τ z (-v)
    rw [maximum_event,← Measure.map_apply ht measurableSet_Iic,h,Measure.map_apply ht measurableSet_Iic]

theorem Agreement.column_law (ha : Agreement σ P Q τ)
    (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Growth σ) :
    IdentDistrib (column τ) (column τ) (P : Measure Passage) (Q : Measure Passage) := by
  have hm := (continuous_column τ).measurable
  refine ⟨hm.aemeasurable,hm.aemeasurable,determine readLine_embedding ?_⟩
  intro s L
  rw [← dual_test readLine_embedding.measurable,← dual_test readLine_embedding.measurable]
  have hv : Measurable (fun x => s.restrict (readLine x)) :=
    (Finset.measurable_restrict s).comp readLine_embedding.measurable
  rw [Measure.map_map hv hm,Measure.map_map hv hm]
  have hz : Function.Injective (fun i : s => (i.val:ℝ)) :=
    Rat.cast_injective.comp Subtype.val_injective
  rw [show ((fun x => s.restrict (readLine x)) ∘ column τ) =
    (fun F (i : s) => column τ F i.val) from rfl,ha.sites hp hq hs hz]

end
end KPZ.Flat
