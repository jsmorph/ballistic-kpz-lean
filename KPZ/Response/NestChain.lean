module

public import KPZ.Response.NestLayer

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

variable {ι : Type} {L : ι → Layer} {M τ σ : ℝ≥0∞} {B U : Set Input} {W : Set Tile}

def chain (L : ι → Layer) : List ι → Set Tile → Set Input → Set Input
  | [], _, _ => Set.univ
  | k :: ks, W, B => ⋃ i ∈ choices (L k) W,
      accepts (L k) i B ∩ chain L ks ((L k).box i) ((L k).bad i)

def rate (M τ : ℝ≥0∞) := 2*(M*τ)^(1/2:ℝ)

def budget (M τ : ℝ≥0∞) : ℕ → ℝ≥0∞ → ℝ≥0∞
  | 0, _ => 1
  | n+1, σ => rate M σ * budget M τ n τ

theorem chain_measurable (h : ∀ i, Controlled (L i) M τ) (l : List ι) (W : Set Tile)
    (hb : MeasurableSet B) : MeasurableSet (chain L l W B) := by
  induction l generalizing W B with
  | nil => exact MeasurableSet.univ
  | cons k ks ih =>
    rw [chain]
    apply MeasurableSet.biUnion (Finset.countable_toSet _)
    intro i hi
    have he := (choice_iff.mp hi).1
    exact (accepts_measurable (h k) he hb).inter (ih _ ((h k).rare i he).measurable)

theorem chain_bound (h : ∀ i, Controlled (L i) M τ) (l : List ι) (hb : Rare W B σ)
    (hm : MeasurableSet U) (hu : Depends Wᶜ U) :
    law (U ∩ chain L l W B) ≤ budget M τ l.length σ * law U := by
  induction l generalizing W B U σ with
  | nil => simp [chain,budget]
  | cons k ks ih =>
    rw [chain,Set.inter_iUnion]
    simp_rw [Set.inter_iUnion,← Set.inter_assoc]
    apply (measure_biUnion_finset_le _ _).trans
    have hs (i : Tile) (hi : i ∈ choices (L k) W) :
        law ((U ∩ accepts (L k) i B) ∩ chain L ks ((L k).box i) ((L k).bad i)) ≤
          budget M τ ks.length τ * law (U ∩ accepts (L k) i B) := by
      obtain ⟨hi,he⟩ := choice_iff.mp hi
      refine ih ((h k).rare i hi) (hm.inter (accepts_measurable (h k) hi hb.measurable)) ?_
      intro x y hxy
      exact and_congr ((hu.mono (Set.compl_subset_compl.mpr he)) hxy)
        (accepts_exterior (L k) i B hxy)
    apply le_trans (Finset.sum_le_sum hs)
    rw [← Finset.mul_sum,List.length_cons,budget,mul_comm (rate M σ),mul_assoc]
    exact mul_le_mul_right (step (h k) hb hm hu) _

theorem chain_total (h : ∀ i, Controlled (L i) M τ) (l : List ι) :
    law (chain L l Set.univ Set.univ) ≤ budget M τ l.length 1 := by
  have hb : Rare Set.univ Set.univ 1 :=
    ⟨MeasurableSet.univ,fun _ _ => by simp⟩
  simpa using chain_bound h l hb MeasurableSet.univ (fun _ _ _ => Iff.rfl)

theorem budget_same (M τ : ℝ≥0∞) (n : ℕ) : budget M τ n τ = rate M τ ^ n := by
  induction n with
  | zero => simp [budget]
  | succ n ih => rw [budget,ih,pow_succ']

theorem budget_succ (M τ σ : ℝ≥0∞) (n : ℕ) :
    budget M τ (n+1) σ = rate M σ * rate M τ ^ n := by
  rw [budget,budget_same]

def root (A : Layer) (i : Tile) (y : Input) :=
  i ∈ A.centers ∧ y ∈ accepts A i Set.univ

def child (A : Layer) (i : Tile) (B : Layer) (j : Tile) (y : Input) :=
  (B.box j ⊆ A.box i) ∧ y ∈ accepts B j (A.bad i)

variable [LinearOrder ι] {l : List ι} {a : ι → Tile} {y : Input}

theorem in_chain (hl : l.SortedLT)
    (h : ∀ k ∈ l, a k ∈ (L k).centers ∧ (L k).box (a k) ⊆ W ∧ y ∈ accepts (L k) (a k) B)
    (hc : ∀ k ∈ l, ∀ j ∈ l, k < j → child (L k) (a k) (L j) (a j) y) :
    y ∈ chain L l W B := by
  induction l generalizing W B with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨hi,hh⟩ := List.sortedLT_cons.mp hl
    obtain ⟨ha,hs,he⟩ := h k (List.mem_cons_self ..)
    refine Set.mem_iUnion₂.mpr ⟨a k,choice_iff.mpr ⟨ha,hs⟩,he,ih hh ?_ ?_⟩
    · intro j hj
      exact ⟨(h j (List.mem_cons_of_mem _ hj)).1,
        hc k (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj) (hi j hj)⟩
    exact fun i hi j hj => hc i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)

theorem in_total (hl : l.SortedLT)
    (h : ∀ k ∈ l, root (L k) (a k) y)
    (hc : ∀ k ∈ l, ∀ j ∈ l, k < j → child (L k) (a k) (L j) (a j) y) :
    y ∈ chain L l Set.univ Set.univ :=
  in_chain hl (fun _ hk => ⟨(h _ hk).1,Set.subset_univ _,(h _ hk).2⟩) hc

end Nest

end Coordinates

end Response

end
end KPZ
