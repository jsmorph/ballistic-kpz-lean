module

public import KPZ.Range.Partition
public import KPZ.MarkedRows.Selected

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Gain MarkedRows
open Classical

variable {s : ℝ≥0} {L M T : ℕ} {x y z a b c j d : ℤ} {R : ℝ}

def zone (L M T : ℕ) : Finset ℤ :=
  (Finset.Icc (-(3*T+M:ℤ)) (3*T+M:ℤ)).image (fun z => z / (L:ℤ))

abbrev Blocks (L M T : ℕ) := Option ↥(zone L M T)

def label (L M T : ℕ) (j : ℤ) : Blocks L M T :=
  if h : j ∈ zone L M T then some ⟨j,h⟩ else none

theorem label_eq {k : ↥(zone L M T)} : label L M T j = some k ↔ j = k.val := by
  unfold label
  split
  · simp [Subtype.ext_iff]
  next h =>
    have he : j ≠ k.val := fun h' => h (h'.symm ▸ k.property)
    simp [he]

def blocks (s : ℝ≥0) (L M T : ℕ) : Partition s (Blocks L M T) where
  tag x := label L M T (x / size s / L)
  box
    | none => ∅
    | some k => Finset.Ico (k.val*L*size s) ((k.val*L+L)*size s)
  active k := k.isSome
  center
    | none => 0
    | some k => k.val*L*size s

theorem quotient_eq (hd : 0 < d) : c/d = j ↔ j*d ≤ c ∧ c < j*d+d :=
  le_antisymm_iff.trans (by rw [and_comm,Int.le_ediv_iff_mul_le hd,Int.ediv_le_iff_le_mul hd])

theorem blocks_mem (hs : 2 ≤ spatialWidth s) (hL : 0 < L) (k : Blocks L M T) (y : ℤ) :
    y ∈ (blocks s L M T).box k ↔
      (blocks s L M T).active k ∧ (blocks s L M T).tag y = k := by
  have hd := (size_bounds hs).1
  cases k with
  | none => simp [blocks]
  | some k =>
    simp only [blocks,Finset.mem_Ico,Option.isSome_some,true_and,label_eq,
      quotient_eq (by exact_mod_cast hL : (0:ℤ) < L),Int.le_ediv_iff_mul_le hd,
      Int.ediv_lt_iff_lt_mul hd]

theorem blocks_near (hs : 2 ≤ spatialWidth s) (k : Blocks L M T) (y : ℤ)
    (hy : y ∈ (blocks s L M T).box k) :
    |(y:ℝ)-(blocks s L M T).center k| ≤ L*spatialWidth s := by
  cases k with
  | none => simp [blocks] at hy
  | some k =>
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hy
    change k.val*L*size s ≤ y at h₁
    change y < (k.val*L+L)*size s at h₂
    have h₃ : 0 ≤ (y:ℝ)-(k.val*L*size s:ℤ) := sub_nonneg.mpr (Int.cast_le.mpr h₁)
    have h₄ : (y:ℝ)-(k.val*L*size s:ℤ) ≤ L*(size s:ℝ) := by
      have hh := Int.cast_le (R := ℝ) |>.mpr h₂.le
      push_cast at hh ⊢
      linarith only [hh]
    rw [show (blocks s L M T).center (some k) = k.val*L*size s from rfl,abs_of_nonneg h₃]
    exact h₄.trans (mul_le_mul_of_nonneg_left (size_bounds hs).2.1 (Nat.cast_nonneg _))

theorem column_bin (hs : 2 ≤ spatialWidth s) (x : ℤ) (m : ℕ) :
    (x+column s m) / size s = x / size s + m :=
  Int.add_mul_ediv_right _ _ (size_bounds hs).1.ne'

theorem close_bin (hs : 2 ≤ spatialWidth s) (hR : 1 ≤ R)
    (hy : |(y:ℝ)-x| ≤ R*spatialWidth s) :
    x/size s-⌊3*R⌋ ≤ y/size s ∧ y/size s ≤ x/size s+⌊3*R⌋ := by
  have h₁ := abs_sub_le_iff.mp (bin_step hs hR hy)
  have h₂ : y/size s-x/size s ≤ ⌊3*R⌋ := Int.le_floor.mpr (by rw [Int.cast_sub]; exact h₁.1)
  have h₃ : x/size s-y/size s ≤ ⌊3*R⌋ := Int.le_floor.mpr (by rw [Int.cast_sub]; exact h₁.2)
  omega

end
end KPZ.Range
