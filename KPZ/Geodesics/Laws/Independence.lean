module

public import KPZ.Geodesics.Laws.SlabLimit
public import Mathlib.Probability.Independence.Process.Basic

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

theorem continuous_independent {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] (f : (i : ι) → Ω → C(X i,ℝ))
    (h : iIndepFun (β := fun i => X i → ℝ) (fun i ω j => f i ω j) μ) :
    iIndepFun f μ := by
  rw [iIndepFun_iff_iIndep] at h ⊢
  simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval,MeasurableSpace.pi,
    MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def] at h ⊢
  exact h

theorem slab_locally_compact (s t : ℝ) : LocallyCompactSpace (SlabPoints s t) := by
  have hs : IsClosed {z : R4up | s ≤ z.1.2.1} := isClosed_le continuous_const (by fun_prop)
  have ht : IsClosed {z : R4up | z.1.2.2.2 ≤ t} := isClosed_le (by fun_prop) continuous_const
  exact (hs.inter ht).locallyCompactSpace

theorem slabs (hw : Tendsto W atTop atTop) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    slab_independent ν := by
  intro m s t hs hd
  let _ : ∀ i, LocallyCompactSpace (SlabPoints (s i) (t i)) :=
    fun i => slab_locally_compact _ _
  apply continuous_independent
  apply iIndepFun.iIndepFun_process
    (X := fun i (z : SlabPoints (s i) (t i)) (F : Passage) => F z.val)
    (fun _ _ => ContinuousMap.measurable_eval _)
  intro I J
  exact slab_finite (ι := I) (κ := fun i => J i)
    (s := fun i => s i) (t := fun i => t i) (fun i => hs i)
    (fun _ _ h => hd (Subtype.val_injective.ne h)) (fun _ z => z.val) hw hk hf

theorem increments (hs : slab_independent ν) : increment_independent ν := by
  intro m s t hst hd
  let e (i : Fin m) : C(ℝ × ℝ,SlabPoints (s i) (t i)) :=
    ⟨fun z => ⟨⟨(z.1,s i,z.2,t i),hst i⟩,le_rfl,le_rfl⟩,by fun_prop⟩
  have hi := hs m s t hst fun i j h =>
    (hd h).mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact hi.comp (fun i f => f.comp (e i))
    (fun i => (ContinuousMap.continuous_precomp _).measurable)

end Laws

end
end KPZ.Geodesics
