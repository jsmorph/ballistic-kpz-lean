module

public import KPZ.Barrier.Mean

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier

variable {n i j k : ℕ} {A B : Set (Sample n)} {S T : Set ℕ}

structure Reads (S : Set ℕ) (A : Set (Sample n)) : Prop where
  measurable : MeasurableSet A
  localize : ∀ ω ν : Sample n, (∀ h : Fin n, (h:ℕ) ∈ S → ω h = ν h) → (ω ∈ A ↔ ν ∈ A)

theorem Reads.mono (h : Reads S A) (hs : S ⊆ T) : Reads T A :=
  ⟨h.measurable,fun ω ν h' => h.localize ω ν (fun i hi => h' i (hs hi))⟩

theorem Reads.inter (ha : Reads S A) (hb : Reads S B) : Reads S (A ∩ B) :=
  ⟨ha.measurable.inter hb.measurable,fun ω ν h => and_congr
    (ha.localize ω ν h) (hb.localize ω ν h)⟩

theorem Reads.compl (h : Reads S A) : Reads S Aᶜ :=
  ⟨h.measurable.compl,fun ω ν h' => not_congr (h.localize ω ν h')⟩

theorem Reads.iInter {ι : Sort*} [Countable ι] {f : ι → Set (Sample n)}
    (h : ∀ i, Reads S (f i)) : Reads S (⋂ i, f i) := by
  refine ⟨MeasurableSet.iInter (fun i => (h i).measurable),?_⟩
  intro ω ν h'
  simp only [Set.mem_iInter]
  exact forall_congr' fun i => (h i).localize _ _ h'

theorem Reads.iUnion {ι : Sort*} [Countable ι] {f : ι → Set (Sample n)}
    (h : ∀ i, Reads S (f i)) : Reads S (⋃ i, f i) := by
  refine ⟨MeasurableSet.iUnion (fun i => (h i).measurable),?_⟩
  intro ω ν h'
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => (h i).localize _ _ h'

theorem Reads.slab (hij : i ≤ j) (hj : j ≤ n) {E : Set Slice} (he : MeasurableSet E) :
    Reads (n := n) (Set.Ico i j) (Barrier.slab i j ⁻¹' E) := by
  refine ⟨(slab_law hij hj).measurable he,?_⟩
  intro ω ν h
  have hp : part i (j-i) ω = part i (j-i) ν := by
    funext u
    rw [part_apply (by omega),part_apply (by omega)]
    exact h _ ⟨by simp,by simp;omega⟩
  simp only [Set.mem_preimage,Barrier.slab,hp]

theorem Reads.indep (ha : Reads (Set.Iio i) A) (hb : Reads (Set.Ici i) B) (hi : i ≤ n) :
    grid 1 n (A ∩ B) = grid 1 n A * grid 1 n B := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  let φ := fun p : Sample i × Sample m => Fin.append p.1 p.2
  let X : Set (Sample i) := {ω | Fin.append ω (fun _ : Fin m => fun _ => []) ∈ A}
  let Y : Set (Sample m) := {ν | Fin.append (fun _ : Fin i => fun _ => []) ν ∈ B}
  have he₁ : φ ⁻¹' A = X ×ˢ Set.univ := by
    ext ⟨ω,ν⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true]
    apply ha.localize
    intro l hl
    obtain ⟨x,rfl⟩ : ∃ x : Fin i, Fin.castAdd m x = l := ⟨⟨l,hl⟩,Fin.ext rfl⟩
    simp only [φ,Fin.append_left]
  have he₂ : φ ⁻¹' B = Set.univ ×ˢ Y := by
    ext ⟨ω,ν⟩
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ,true_and]
    apply hb.localize
    intro l hl
    obtain ⟨x,rfl⟩ : ∃ x : Fin m, Fin.natAdd i x = l := by
      rw [Set.mem_Ici] at hl
      exact ⟨⟨l-i,by omega⟩,Fin.ext (Nat.add_sub_of_le hl)⟩
    simp only [φ,Fin.append_right]
  have he : φ ⁻¹' (A ∩ B) = X ×ˢ Y := by
    rw [Set.preimage_inter,he₁,he₂]
    ext; simp
  have hp : MeasurePreserving φ ((grid 1 i).prod (grid 1 m)) (grid 1 (i+m)) :=
    append_grid _ _ _
  rw [← hp.measure_preimage (ha.measurable.inter hb.measurable).nullMeasurableSet,
    ← hp.measure_preimage ha.measurable.nullMeasurableSet,
    ← hp.measure_preimage hb.measurable.nullMeasurableSet,he,he₁,he₂,
    Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]

end
end KPZ.PressureBlocks
