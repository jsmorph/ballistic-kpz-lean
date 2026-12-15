module

public import KPZ.Range.Blocks

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Gain MarkedRows
open Classical

variable {s : ℝ≥0} {L M T : ℕ} {x y z a b c j d : ℤ} {R : ℝ}

theorem card_interval (a b : ℤ) (hab : a ≤ b) :
    ((Finset.Icc a b).card:ℝ) = b+1-a := by
  exact_mod_cast Int.card_Icc_of_le a b (by omega)

theorem hits_bound (hs : 2 ≤ spatialWidth s) (L M T : ℕ) (x : ℤ) (hR : 1 ≤ R) :
    ((Finset.univ.filter fun k => (blocks s L M T).hit k x R).card : ℝ) ≤ 24*R := by
  let S := Finset.Icc (x/size s-⌊3*R⌋) (x/size s+⌊3*R⌋)
  let f (i : ℤ) := label L M T (i / L)
  have h₁ : (Finset.univ.filter fun k => (blocks s L M T).hit k x R) ⊆ S.image f := by
    intro k hk
    obtain ⟨_,_,y,he,hy⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_image.mpr ⟨y/size s,Finset.mem_Icc.mpr (close_bin hs hR hy),he⟩
  apply le_trans (Nat.cast_le.mpr ((Finset.card_le_card h₁).trans Finset.card_image_le))
  have hh := Int.floor_nonneg.mpr (show 0 ≤ 3*R by linarith)
  unfold S
  rw [card_interval _ _ (by omega)]
  push_cast
  linarith only [Int.floor_le (3*R),hR]

theorem shifts_bound (hs : 2 ≤ spatialWidth s) (hL : 0 < L) (k : Blocks L M T)
    (x : ℤ) (hR : 1 ≤ R) :
    ((Finset.univ.filter fun m : Fin M => (blocks s L M T).hit k (x+column s m.val) R).card :
      ℝ) ≤ 24*(L+R) := by
  cases k with
  | none =>
    simp only [Partition.hit,blocks,Option.isSome_none,Bool.false_eq_true,false_and,
      Finset.filter_false,Finset.card_empty,Nat.cast_zero]
    positivity
  | some j =>
    let S := Finset.Icc (j.val*L-⌊3*R⌋) (j.val*L+L+⌊3*R⌋)
    let f := fun m : Fin M => x/size s+(m.val:ℤ)
    have hi : Function.Injective f := by
      intro m n he
      exact Fin.val_injective (Int.natCast_inj.mp (add_left_cancel he))
    refine le_trans (Nat.cast_le.mpr
      (Finset.card_le_card_of_injOn (t := S) f ?_ hi.injOn)) ?_
    · intro m hm
      obtain ⟨_,_,y,he,hy⟩ := Finset.mem_filter.mp hm
      have h₁ := close_bin hs hR hy
      rw [column_bin hs] at h₁
      have h₂ := (quotient_eq (by exact_mod_cast hL : (0:ℤ) < L)).mp (label_eq.mp he)
      apply Finset.mem_Icc.mpr
      unfold f
      omega
    have hh := Int.floor_nonneg.mpr (show 0 ≤ 3*R by linarith)
    unfold S
    rw [card_interval _ _ (by omega)]
    push_cast
    linarith only [Int.floor_le (3*R),hR,Nat.cast_nonneg (α := ℝ) L]

end
end KPZ.Range
