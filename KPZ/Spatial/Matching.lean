module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f : X → Z} {g : Y → Z}

omit [IsProbabilityMeasure μ] in
private theorem split (μ : Measure X) (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) :
    (∑' z : Z, μ (A ∩ f ⁻¹' {z})) = μ A := by
  have hd : Pairwise (fun i j => Disjoint (A ∩ f ⁻¹' {i}) (A ∩ f ⁻¹' {j})) := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hy => hij ((show f x = i from hx.2).symm.trans hy.2)
  rw [← measure_iUnion hd (fun z => hA.inter (hf (measurableSet_singleton z)))]
  congr 1
  ext x
  simp

private theorem cancel {A B : Set X} :
    (μ B)⁻¹ * (μ B * μ (A ∩ B)) = μ (A ∩ B) := by
  by_cases he : μ B = 0
  · rw [measure_mono_null inter_subset_right he,mul_zero,mul_zero]
  exact ENNReal.inv_mul_cancel_left he (measure_ne_top _ _)

/-- Couple two spaces by identifying countably valued observations of the same law. -/
theorem match_observations (hf : Measurable f) (hg : Measurable g) (he : μ.map f = ν.map g) :
    ∃ P : ProbabilityMeasure (X × Y), MeasurePreserving Prod.fst (P : Measure (X × Y)) μ ∧
      MeasurePreserving Prod.snd (P : Measure (X × Y)) ν ∧
      ∀ᵐ p ∂(P : Measure (X × Y)), f p.1 = g p.2 := by
  let U (z : Z) := f ⁻¹' {z}
  let V (z : Z) := g ⁻¹' {z}
  have hm (z : Z) : μ (U z) = ν (V z) := by
    unfold U V
    rw [← Measure.map_apply hf (measurableSet_singleton z),he,
      Measure.map_apply hg (measurableSet_singleton z)]
  let P := Measure.sum fun z => (μ (U z))⁻¹ • ((μ.restrict (U z)).prod (ν.restrict (V z)))
  have h₁ : MeasurePreserving Prod.fst P μ := by
    refine ⟨measurable_fst,?_⟩
    ext A hA
    unfold P
    rw [Measure.map_apply measurable_fst hA,Measure.sum_apply _ (measurable_fst hA)]
    apply Eq.trans _ (split μ hf hA)
    apply tsum_congr
    intro z
    rw [smul_apply,smul_eq_mul,show Prod.fst ⁻¹' A = A ×ˢ (univ : Set Y) by ext;simp,
      Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply hA,← hm,mul_comm _ (μ (U z))]
    exact cancel
  have h₂ : MeasurePreserving Prod.snd P ν := by
    refine ⟨measurable_snd,?_⟩
    ext B hB
    unfold P
    rw [Measure.map_apply measurable_snd hB,Measure.sum_apply _ (measurable_snd hB)]
    apply Eq.trans _ (split ν hg hB)
    apply tsum_congr
    intro z
    rw [smul_apply,smul_eq_mul,show Prod.snd ⁻¹' B = (univ : Set X) ×ˢ B by ext;simp,
      Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply hB,hm]
    exact cancel
  have hp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.aemeasurable (μ := P))).mp (by rw [h₁.map_eq]; infer_instance)
  refine ⟨⟨P,hp⟩,h₁,h₂,?_⟩
  apply Measure.ae_sum_iff.mpr
  intro z
  have h : ∀ᵐ p ∂(μ.restrict (U z)).prod (ν.restrict (V z)), f p.1 = g p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (hf (measurableSet_singleton z))),Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (hg (measurableSet_singleton z)))] with p hp hq
    exact (show f p.1 = z from hp).trans (show g p.2 = z from hq).symm
  rw [ae_iff,smul_apply,ae_iff.mp h,smul_zero]

end
end KPZ.Spatial
