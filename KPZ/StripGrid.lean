module

public import KPZ.GridIndep
public import KPZ.StripEvent

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal Witness
noncomputable section

variable {n H : ℕ} {B : Box} {c d R : ℝ}

def bands (c d R : ℝ) (i : Fin n) := band (c+d*i.val) R

def Covers (B : Box) (c d R : ℝ) (n : ℕ) : Prop :=
  ∀ j : ℕ, j < n → band (c+d*j) R ⊆ B

theorem eventually_covers (c d R : ℝ) (n : ℕ) :
    ∀ᶠ B : Box in atTop, Covers B c d R n := by
  filter_upwards [eventually_ge_atTop ((Finset.range n).biUnion fun j => band (c+d*j) R)]
    with B h i hi
  exact (Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr hi)).trans h

def stripHistory (c d R : ℝ) (ω : Fin n → Slice) : History :=
  (List.ofFn (observe (bands c d R) ω)).flatten

@[fun_prop] theorem measurable_stripHistory (c d R : ℝ) :
    Measurable (stripHistory (n := n) c d R) :=
  (Measurable.of_discrete (f := fun v : Fin n → History => (List.ofFn v).flatten)).comp
    (measurable_observe _)

theorem tube_slices (hB : Covers B c d R n) {ω : Fin n → Slice}
    (hc : ∀ i, Consistent (ω i)) :
    tube c d R (slices ω B) = stripHistory c d R ω := by
  unfold slices stripHistory observe bands
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,tube_cons,List.flatten_cons]
    simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero]
    rw [hc 0 _ _ (by simpa using hB 0 (by omega))]
    have he (i : ℕ) : c+d*((i+1 : ℕ) : ℝ) = c+d+d*i := by push_cast; ring
    have hB' : Covers B (c+d) d R n := by
      intro i hi
      rw [← he]
      exact hB _ (by omega)
    simp only [Fin.val_succ,he]
    exact congrArg (_ ++ ·) (ih hB' (fun i => hc i.succ))

theorem strip_sub_collapse (hB : Covers B c d R n) {ω : Fin n → Slice}
    (hc : ∀ i, Consistent (ω i)) :
    (stripHistory c d R ω).Sublist (collapse ω B) := by
  rw [← tube_slices hB hc]
  exact tube_sublist _ _ _ _

def StripHit (c d R : ℝ) (n : ℕ) (r : History) (x y : ℤ) (k : ℕ) : Prop :=
  x ∈ band c R ∧ y ∈ band (c+d*n) R ∧ Leg r x y k

def fastSet (c d R p u : ℝ) (n : ℕ) : Set History :=
  {r | ∃ x y k, StripHit c d R n r x y k ∧ u < k + p*((y : ℝ)-x)}

def rareSet (c b K s : ℝ) (n : ℕ) : Set History :=
  {r | ∃ x y k, StripHit c b (8*s) n r x y k ∧ profile b * n - K*s < k}

theorem cross_iff_hit (hB : Covers B c d R n) {ω : Fin n → Slice}
    (hc : ∀ i, Consistent (ω i)) (x y : ℤ) (k : ℕ) :
    Cross c d R (slices ω B) x y k ↔ StripHit c d R n (stripHistory c d R ω) x y k := by
  rw [Cross,StripHit,slices_length,tube_slices hB hc]

theorem fast_iff_mem (hB : Covers B c d R n) {ω : Fin n → Slice}
    (hc : ∀ i, Consistent (ω i)) (p u : ℝ) :
    Fast c d R p u (slices ω B) ↔ stripHistory c d R ω ∈ fastSet c d R p u n := by
  simp only [Fast,fastSet,Set.mem_ofPred_eq,cross_iff_hit hB hc]

theorem rare_iff_mem {b K s : ℝ} (hB : Covers B c b (8*s) n) {ω : Fin n → Slice}
    (hc : ∀ i, Consistent (ω i)) :
    RareAt c b K s (slices ω B) ↔ stripHistory c b (8*s) ω ∈ rareSet c b K s n := by
  simp only [RareAt,rareSet,Set.mem_ofPred_eq,cross_iff_hit hB hc,slices_length]

def stripProb (τ : ℝ≥0) (n : ℕ) (c d R : ℝ) (A : Set History) :=
  (grid τ n).real (stripHistory c d R ⁻¹' A)

theorem stripProb_eq (τ : ℝ≥0) (n : ℕ) (c d R : ℝ) (A : Set History) :
    stripProb τ n c d R A =
    (Measure.pi (fun i : Fin n => historyLaw (bands c d R i) τ)).real
      {v | (List.ofFn v).flatten ∈ A} :=
  (grid_boxes τ (bands (n := n) c d R)).measureReal_preimage
    (s := {v | (List.ofFn v).flatten ∈ A}) MeasurableSet.of_discrete.nullMeasurableSet

theorem stripProb_fast (τ : ℝ≥0) (hB : Covers B c d R n) (p u : ℝ) :
    stripProb τ n c d R (fastSet c d R p u n) =
      (grid τ n).real {ω | Fast c d R p u (slices ω B)} := by
  apply measureReal_congr
  filter_upwards [grid_consistent τ n] with ω hc
  exact (fast_iff_mem hB hc p u).symm

theorem stripProb_rare (τ : ℝ≥0) {b K s : ℝ} (hB : Covers B c b (8*s) n) :
    stripProb τ n c b (8*s) (rareSet c b K s n) =
      (grid τ n).real {ω | RareAt c b K s (slices ω B)} := by
  apply measureReal_congr
  filter_upwards [grid_consistent τ n] with ω hc
  exact (rare_iff_mem hB hc).symm

end
end KPZ
