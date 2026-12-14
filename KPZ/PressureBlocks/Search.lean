module

public import KPZ.PressureBlocks.Reads

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier

variable {n : ℕ} {ι : Type*} [Countable ι] {t : ι → ℕ}
  {F G : ι → Set (Sample n)} {A : Set (Sample n)} {p : ℝ}

def rank (t : ι → ℕ) (i : ι) : ℕ ×ₗ ℕ :=
  letI := Encodable.ofCountable ι
  toLex (t i, Encodable.encode i)

theorem rank_injective (t : ι → ℕ) : Function.Injective (rank t) := by
  let _ := Encodable.ofCountable ι
  intro i j he
  exact Encodable.encode_injective (congrArg (fun x => (ofLex x).2) he)

theorem rank_time {i j : ι} (h : rank t i < rank t j) : t i ≤ t j := by
  rw [Prod.Lex.lt_iff] at h
  exact h.elim (fun h => h.le) (fun h => h.1.le)

def first (t : ι → ℕ) (F : ι → Set (Sample n)) (i : ι) :=
  F i ∩ ⋂ j, ⋂ (_ : rank t j < rank t i), (F j)ᶜ

theorem first_union (t : ι → ℕ) (F : ι → Set (Sample n)) :
    (⋃ i, first t F i) = ⋃ i, F i := by
  ext ω
  rw [Set.mem_iUnion,Set.mem_iUnion]
  constructor
  · exact fun ⟨i,h⟩ => ⟨i,h.1⟩
  intro h
  have hw := InvImage.wf (rank t) wellFounded_lt
  let I := {i | ω ∈ F i}
  refine ⟨hw.min I h,hw.min_mem I h,Set.mem_iInter₂.mpr ?_⟩
  exact fun _ h' h'' => hw.not_lt_min I h'' h'

theorem first_disjoint (t : ι → ℕ) (F : ι → Set (Sample n)) :
    Pairwise (Function.onFun Disjoint (first t F)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne ((rank_injective t).ne hij) with h|h
  · exact Set.mem_iInter₂.mp hj.2 i h hi.1
  exact Set.mem_iInter₂.mp hi.2 j h hj.1

theorem search (t : ι → ℕ) (V : ι → Set ℕ)
    (hv : ∀ i j, t j ≤ t i → V j ⊆ V i) (hf : ∀ i, Reads (V i) (F i))
    (hg : ∀ i, MeasurableSet (G i))
    (hi : ∀ i E, Reads (V i) E → grid 1 n (E ∩ G i) = grid 1 n E * grid 1 n (G i))
    (hp : ∀ i, p ≤ (grid 1 n).real (G i))
    (ha : ∀ ω, Coherent ω → ∀ i, ω ∈ F i → ω ∈ G i → ω ∈ A) :
    (grid 1 n).real (⋃ i, F i) * p ≤ (grid 1 n).real A := by
  let H := first t F
  have hh (i) : Reads (V i) (H i) :=
    (hf i).inter (Reads.iInter fun j => Reads.iInter fun h =>
      ((hf j).compl.mono (hv i j (rank_time h))))
  have hd := first_disjoint t F
  have hd' : Pairwise (Function.onFun Disjoint (fun i => H i ∩ G i)) :=
    fun _ _ h => (hd h).mono Set.inter_subset_left Set.inter_subset_left
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ofReal_measureReal,
    ← first_union t F,measure_iUnion hd (fun i => (hh i).measurable),← ENNReal.tsum_mul_right]
  apply le_trans (b := grid 1 n (⋃ i, H i ∩ G i))
  · rw [measure_iUnion hd' (fun i => (hh i).measurable.inter (hg i))]
    apply tsum_le_tsum
    intro i
    dsimp only
    rw [hi i _ (hh i)]
    have h := ENNReal.ofReal_le_ofReal (hp i)
    rw [ofReal_measureReal] at h
    exact mul_le_mul_right h _
  apply measure_mono_ae
  filter_upwards [coherent_ae 1 n] with ω hc hω
  obtain ⟨i,h₁,h₂⟩ := Set.mem_iUnion.mp hω
  exact ha ω hc i h₁.1 h₂

theorem search_forward (t : ι → ℕ) (ht : ∀ i, t i ≤ n)
    (hf : ∀ i, Reads (Set.Iio (t i)) (F i)) (hg : ∀ i, Reads (Set.Ici (t i)) (G i))
    (hp : ∀ i, p ≤ (grid 1 n).real (G i))
    (ha : ∀ ω, Coherent ω → ∀ i, ω ∈ F i → ω ∈ G i → ω ∈ A) :
    (grid 1 n).real (⋃ i, F i) * p ≤ (grid 1 n).real A :=
  search t (fun i => Set.Iio (t i)) (fun _ _ h => Set.Iio_subset_Iio h) hf
    (fun i => (hg i).measurable) (fun i _ he => he.indep (hg i) (ht i)) hp ha

theorem search_backward (t : ι → ℕ) (ht : ∀ i, t i ≤ n)
    (hf : ∀ i, Reads (Set.Ici (t i)) (F i)) (hg : ∀ i, Reads (Set.Iio (t i)) (G i))
    (hp : ∀ i, p ≤ (grid 1 n).real (G i))
    (ha : ∀ ω, Coherent ω → ∀ i, ω ∈ F i → ω ∈ G i → ω ∈ A) :
    (grid 1 n).real (⋃ i, F i) * p ≤ (grid 1 n).real A := by
  refine search (fun i => n-t i) (fun i => Set.Ici (t i)) ?_ hf
    (fun i => (hg i).measurable) ?_ hp ha
  · intro i j hij
    apply Set.Ici_subset_Ici.mpr
    have := ht i
    omega
  intro i E he
  rw [Set.inter_comm,mul_comm]
  exact (hg i).indep he (ht i)

end
end KPZ.PressureBlocks
