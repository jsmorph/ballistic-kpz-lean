module

public import KPZ.Reconstruction.Compose

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

open KPZDirectedLandscape.FieldProbability

theorem Agreement.joint (ha : Agreement σ P Q) (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) (v : Fin m → R4up) :
    (P : Measure Passage).map (fun F i => F (v i)) =
      (Q : Measure Passage).map (fun F i => F (v i)) := by
  let s (i : Fin m) := (v i).val.2.1
  let t (i : Fin m) := (v i).val.2.2.2
  let E := Finset.univ.image s ∪ Finset.univ.image t
  have h₁ (i : Fin m) : s i ∈ E :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i))
  have h₂ (i : Fin m) : t i ∈ E :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
  choose g hg he using fun i => factor (h₁ i) (h₂ i) (v i).prop (v i).val.1 (v i).val.2.2.1
  let G (w : Panels E) := fun i => g i w
  have hG : Measurable G := Measurable.of_eval hg
  have h (R : FieldLaw) (hR : metric_composition R) :
      (R : Measure Passage).map (fun F i => F (v i)) =
        ((R : Measure Passage).map (adjacent E)).map G := by
    rw [Measure.map_map hG (measurable_adjacent E)]
    apply Measure.map_congr
    filter_upwards [hR] with F hF
    exact funext fun i => (he i F hF).symm
  rw [h P hp.field.composition,h Q hq.field.composition,ha.adjacent_law hp hq hs]

theorem equal (hp : Normalized σ P) (hq : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : Agreement σ P Q) : P = Q := by
  apply eq_of_fieldMarginal_eq_on_dense dense_univ
  intro m v
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_fieldMarginal,toMeasure_fieldMarginal]
  exact ha.joint hp hq hs (fun i => (v i).val)

end
end KPZ.Reconstruction
