module

public import KPZ.Geodesics.Laws.Translation
public import KPZ.Geodesics.Laws.Reflection
public import KPZ.Geodesics.Laws.Reversal
public import KPZ.Geodesics.Laws.Independence
public import KPZ.Geodesics.Free.Theorem
public import KPZ.Centered.Theorem
public import KPZ.Intrinsic.Theorem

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

structure Invariants (ν : FieldLaw) : Prop where
  translations : ∀ x s, MeasurePreserving (shiftField x s) (ν : Measure Passage) ν
  reflection : MeasurePreserving reflectField (ν : Measure Passage) ν
  reversal : MeasurePreserving reverseField (ν : Measure Passage) ν
  slabs : slab_independent ν
  increments : increment_independent ν

theorem invariants (hw : Tendsto W atTop atTop) (ha : Tendsto A atTop atTop)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    Invariants ν :=
  ⟨shifts hw hk hf,reflects hw hk hf,reverses hw ha hk hf,
    slabs hw hk hf,increments (slabs hw hk hf)⟩

structure Limit (ν : FieldLaw) : Prop extends Invariants ν where
  geometry : ∀ᵐ F ∂(ν : Measure Passage), Geometry F
  composition : metric_composition ν
  moments : ∀ K : Set R4up, IsCompact K → ∀ p : ℝ, 0 < p →
    (∫⁻ f, supPower K p f ∂(ν : Measure Passage)) ≠ ∞

theorem limit (hs : Scales W A B) (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    Limit ν := by
  have hu : Scaled W A := ⟨B,hs.factor,hs.eventually.mono fun _ h => h.1⟩
  have hg := geometry Centered.tail hs hk hf
  obtain ⟨hw,ha⟩ := large hs
  exact ⟨invariants hw ha hk hf,hg,composition_of_geometry hg,
    fun _ hK _ hp => hu.limit_supremum Centered.tail hK hp hf⟩

structure Result (W A : ℕ → ℝ) (X : ℕ → Slice → ℝ) : Prop where
  tight : IsTightMeasureSet (range fun n => (law n (W n) (A n) : Measure Passage))
  uniform : ∀ K : Set R4up, IsCompact K → ∀ p : ℝ, 0 < p → ∃ L : ℝ≥0∞, L ≠ ∞ ∧
    ∀ n, (∫⁻ f, supPower K p f ∂(law n (W n) (A n) : Measure Passage)) ≤ L
  limits : ∀ {k : ℕ → ℕ} {ν : FieldLaw}, Tendsto k atTop atTop →
    Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν) →
    Limit ν ∧ Free.Convergence k (fun j => X (k j)) ν

theorem comparable (hs : Scales W A B) (ha : ∀ᶠ n in atTop, A n ≤ B*beta n) :
    Result W A (fun n => Free.flat n (A n)) := by
  have hu : Scaled W A := ⟨B,hs.factor,hs.eventually.mono fun _ h => h.1⟩
  exact ⟨hu.tight Centered.tail,fun _ hK _ hp => hu.supremum Centered.tail hK hp,
    fun hk hf => ⟨limit hs hk hf,Free.convergence Centered.tail hs ha hk hf⟩⟩

/-- Theorem 19.4 for the pressure scales. -/
theorem pressure_fields :
    Result (fun n => spatialWidth n) (fun n => beta n) (fun n => fluctuation beta n) := by
  rw [show (fun n : ℕ => fluctuation beta n) = (fun n => Free.flat n (beta n)) by
    funext n ω
    simp only [Free.flat,fluctuation,NNReal.coe_natCast]]
  exact comparable pressure (Eventually.of_forall fun _ => by simp)

theorem Result.subsequence {X : ℕ → Slice → ℝ} (h : Result W A X)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∃ (ν : FieldLaw) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j => law (m (k j)) (W (m (k j))) (A (m (k j)))) atTop (𝓝 ν) ∧
      Limit ν ∧ Free.Convergence (m ∘ k) (fun j => X (m (k j))) ν := by
  have ht := h.tight.subset (Set.range_comp_subset_range m _)
  obtain ⟨ν,k,hk,hν⟩ := exists_subseq_tendsto_of_tight (fun j => law (m j) (W (m j)) (A (m j))) ht
  exact ⟨ν,k,hk,hν,h.limits (hm.comp hk.tendsto_atTop) hν⟩

end Laws

end
end KPZ.Geodesics
