module

public import KPZ.ReferenceCompact.Blocks
public import KPZ.ReferenceCompact.Symmetry
public import KPZ.Geodesics.Laws.Independence

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
  {S : I → Set ℤ} {s₀ t₃ : I → ℝ}

omit [∀ i, Fintype (J i)] in
theorem grid_independent (n : ℕ) (hs : ∀ i, s₀ i < t₃ i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s₀ i) (t₃ i)) (Ioo (s₀ j) (t₃ j))))
    (q : (i : I) → J i → SlabPoints (s₀ i) (t₃ i)) :
    iIndepFun (β := fun i => J i → ℝ)
      (fun i (z : Environment) j => scaled n (rounded n (q i j).val) z) field := by
  let f (i : I) (w : rows n (s₀ i) (t₃ i) → Row) (j : J i) :=
    scaled n (rounded n (q i j).val) (padded _ w)
  have hm (i : I) : Measurable (f i) := Measurable.of_eval fun _ =>
    (continuous_scaled _ _).measurable.comp (measurable_padded _)
  apply ((blocks_independent (rows_disjoint n hs hd)).comp f hm).congr
  intro i
  exact Eventually.of_forall fun z => funext fun j => scaled_rows n (q i j) z

theorem Joint.slab_finite (h : Joint κ Q γ) (hs : ∀ i, s₀ i < t₃ i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s₀ i) (t₃ i)) (Ioo (s₀ j) (t₃ j))))
    (q : (i : I) → J i → SlabPoints (s₀ i) (t₃ i)) :
    iIndepFun (β := fun i => J i → ℝ)
      (fun i (F : Passage) j => F (q i j).val) (Q : Measure Passage) := by
  let obs (F : Passage) (i : I) (j : J i) := F (q i j).val
  let gridObs (n : ℕ) (z : Environment) (i : I) (j : J i) :=
    scaled n (rounded n (q i j).val) z
  have hm : Measurable obs :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hg (n : ℕ) : Measurable (gridObs n) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => (continuous_scaled _ _).measurable
  let X (n : ℕ) (w : Draw) := gridObs (κ n) (w.1 (κ n))
  let Y (w : Draw) := obs w.2
  have hx (n) : Measurable (X n) := (hg _).comp (h.lattice _).measurable
  have hy : Measurable Y := hm.comp measurable_snd
  have ht : ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun n => X n w) atTop (𝓝 (Y w)) := by
    filter_upwards [h.limit] with w hw
    have he : Approaches atTop κ (fun n => w.1 (κ n)) w.2 := ⟨h.diverges,hw⟩
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => he.read (q i j).val
  have hv := (tendstoInDistribution_of_ae_tendsto
    (fun j => (hx j).aemeasurable) hy.aemeasurable ht).tendsto
  have he : (γ : Measure Draw).map Y = (Q : Measure Passage).map obs := by
    rw [← h.landscape.map_eq,Measure.map_map hm measurable_snd]
    rfl
  apply (Laws.joint (μ := (Q : Measure Passage)) hm).mp
  rw [← he]
  have hh := iIndepFun_eval_of_probabilityMeasure_tendsto hv
  apply hh
  filter_upwards with n
  have he' : (γ : Measure Draw).map (X n) = field.map (gridObs (κ n)) := by
    rw [← (h.lattice (κ n)).map_eq,Measure.map_map (hg _) (h.lattice _).measurable]
    rfl
  change iIndepFun _ ((γ : Measure Draw).map (X n))
  rw [he']
  exact (Laws.joint (hg _)).mpr (grid_independent _ hs hd q)

theorem Joint.slabs (h : Joint κ Q γ) : slab_independent Q := by
  intro m s t hs hd
  let _ : ∀ i, LocallyCompactSpace (SlabPoints (s i) (t i)) :=
    fun i => Laws.slab_locally_compact _ _
  apply Laws.continuous_independent
  apply iIndepFun.iIndepFun_process
    (X := fun i (z : SlabPoints (s i) (t i)) (F : Passage) => F z.val)
    (fun _ _ => ContinuousMap.measurable_eval _)
  intro A B
  exact h.slab_finite (I := A) (J := fun i => B i)
    (s₀ := fun i => s i) (t₃ := fun i => t i) (fun i => hs i)
    (fun _ _ he => hd (Subtype.val_injective.ne he)) (fun _ z => z.val)

end
end KPZ.ReferenceCompact
