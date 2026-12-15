module

public import KPZ.Range.PartitionTheorem

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Gain MarkedRows
open Classical

variable {s : ℝ≥0} {L M T : ℕ} {x y z a b c j d : ℤ} {R : ℝ}

theorem cell_partition (hs : 2 ≤ spatialWidth s) (hL : 0 < L) (hM : L ≤ M) (hT : 0 < T) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Nonempty K) (P : Partition s K),
      P.Fits L M T ∧ ∀ x y, x / size s = y / size s → P.tag x = P.tag y := by
  refine ⟨Blocks L M T,inferInstance,inferInstance,inferInstance,blocks s L M T,
    ⟨blocks_mem hs hL,blocks_near hs,fun x _ hR => hits_bound hs L M T x hR,
      fun k x _ hR => shifts_bound hs hL k x hR,fun x _ hR => misses_bound hs hL hM hT x hR⟩,?_⟩
  intro x y he
  simp only [blocks,he]

theorem tag_column {K : Type*} {P : Partition s K} (hs : 2 ≤ spatialWidth s)
    (hc : ∀ x y, x / size s = y / size s → P.tag x = P.tag y) (x : ℤ) (m : ℕ) :
    P.tag (x+column s m) = P.tag ((x/size s)*(size s)+column s m) := by
  apply hc
  rw [column_bin hs,column_bin hs,Int.mul_ediv_cancel _ (size_bounds hs).1.ne']

end
end KPZ.Range
