module

public import KPZ.Geodesics.Laws.SlabGrid

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Laws

open Intrinsic Intervals Interpolation Fields Calibration
open KPZDirectedLandscape.FieldProbability

variable {W A : ℕ → ℝ} {k : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T : ℝ≥0}
  {i j o : ℤ} {n m : ℕ} {ρ : Timeline} {w α : ℝ}
  {q : R4up} {v : Vertex} {l : ℤ}

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {S : ι → Finset ℝ}

theorem joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {Y : Ω → ∀ i, X i}
    (hm : Measurable Y) :
    iIndepFun (fun i (x : ∀ i, X i) => x i) (μ.map Y) ↔
      iIndepFun (fun i ω => Y ω i) μ := by
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => Y ω i)
      (fun i => ((measurable_pi_apply i).comp hm).aemeasurable)]
  change (μ.map Y).map id = _ ↔ _
  simp only [Measure.map_id,Measure.map_map (measurable_pi_apply _) hm,Function.comp_def]

theorem slab_finite {s t : ι → ℝ} (hs : ∀ i, s i < t i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))))
    (z : (i : ι) → κ i → SlabPoints (s i) (t i))
    (hw : Tendsto W atTop atTop) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    iIndepFun (β := fun i => κ i → ℝ) (fun i (F : Passage) j => F (z i j).val)
      (ν : Measure Passage) := by
  let q : (i : ι) → κ i → R4up := fun i j => (z i j).val
  let g (n : ℕ) (i : ι) (j : κ i) := selected n (W n) (q i j)
  have hg : Tendsto g atTop (𝓝 q) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => vertex_tends hw _
  let obs : C(((i : ι) → κ i → R4up) × Passage,(i : ι) → κ i → ℝ) :=
    ⟨fun z i j => z.2 (z.1 i j),continuous_pi fun i => continuous_pi fun j =>
      continuous_snd.eval (by fun_prop)⟩
  have hm (x : (i : ι) → κ i → R4up) : Measurable (fun F => obs (x,F)) :=
    (obs.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hu := vary hf obs (hg.comp hk)
  apply (joint (μ := (ν : Measure Passage)) (hm q)).mp
  rw [← ProbabilityMeasure.toMeasure_map]
  apply iIndepFun_eval_of_probabilityMeasure_tendsto hu
  filter_upwards [hk.eventually (grid_independent hs hd z hw A)] with n hn
  rw [ProbabilityMeasure.toMeasure_map,law_eq,
    Measure.map_map (hm _) (measurable_field _ _ _)]
  exact (joint ((hm _).comp (measurable_field _ _ _))).mpr hn

end Laws

end
end KPZ.Geodesics
