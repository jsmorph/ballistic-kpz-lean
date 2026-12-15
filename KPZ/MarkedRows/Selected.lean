module

public import KPZ.MarkedRows.Variation
public import KPZ.Centered.Cuts

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered

variable {n : ℕ} {s : ℝ≥0} {ω : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ}

structure Chosen (s : ℝ≥0) (ω : Sample n) (x : ℕ → ℤ) (R : Fin n → ℝ) : Prop where
  start : x 0 = 0
  finish : x n = 0
  optimal : ∃ P : Track, Optimal n s (n*s) 0 ω P ∧ ∀ j ≤ n, P.site j = x j
  one : ∀ i, 1 ≤ R i
  jump : ∀ i : Fin n, |(x (i.val+1):ℝ)-x i.val| ≤ R i*spatialWidth s
  reference : ∀ i : Fin n, Centered.reference s (x (i.val+1)-x i.val) ≤ R i*beta s
  leg : ∀ i : Fin n, ∀ B : Box, (∀ y : ℤ, |(y:ℝ)-x i.val| ≤ R i*spatialWidth s → y ∈ B) →
    ∃ k, Leg (ω i B) (x i.val) (x (i.val+1)) k ∧
      Q0 s (x i.val) (x (i.val+1)) (ω i) = speed*s-k

def size (s : ℝ≥0) : ℤ := ⌊spatialWidth s⌋₊

theorem size_bounds (hs : 2 ≤ spatialWidth s) :
    0 < size s ∧ (size s:ℝ) ≤ spatialWidth s ∧ spatialWidth s ≤ 2*(size s:ℝ) := by
  have h : 0 < ⌊spatialWidth s⌋₊ := Nat.floor_pos.mpr (by linarith)
  unfold size
  rw [Int.cast_natCast]
  exact ⟨by positivity,Nat.floor_le (by linarith),by linarith [Nat.lt_floor_add_one (spatialWidth s)]⟩

theorem bin_bounds (hs : 2 ≤ spatialWidth s) (y : ℤ) :
    0 ≤ (y:ℝ) - (size s:ℝ)*↑(y/size s) ∧ (y:ℝ) - (size s:ℝ)*↑(y/size s) ≤ size s := by
  have hm := (size_bounds hs).1
  have hy := Int.emod_nonneg y hm.ne'
  have hy' := (Int.emod_lt_of_pos y hm).le
  rw [Int.emod_def] at hy hy'
  exact ⟨by exact_mod_cast hy,by exact_mod_cast hy'⟩

theorem bin_near (hs : 2 ≤ spatialWidth s) (y : ℤ) :
    |((y - size s*(y/size s):ℤ):ℝ)| ≤ spatialWidth s := by
  rw [Int.cast_sub,Int.cast_mul,abs_of_nonneg (bin_bounds hs _).1]
  exact (bin_bounds hs y).2.trans (size_bounds hs).2.1

theorem bin_step {r : ℝ} {a b : ℤ} (hs : 2 ≤ spatialWidth s)
    (hr : 1 ≤ r) (h : |(b:ℝ)-a| ≤ r*spatialWidth s) :
    |((b/size s:ℤ):ℝ) - ↑(a/size s)| ≤ 3*r := by
  obtain ⟨hm,_,hw⟩ := size_bounds hs
  have hp : 0 < (size s:ℝ) := by exact_mod_cast hm
  obtain ⟨ha,ha'⟩ := bin_bounds hs a
  obtain ⟨hb,hb'⟩ := bin_bounds hs b
  have hv := (abs_le.mp h)
  have hu := mul_le_mul_of_nonneg_left hw (zero_le_one.trans hr)
  have ht := le_mul_of_one_le_left hp.le hr
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [ha,ha',hb,hb',hv.1,hv.2,hu,ht]

theorem Chosen.variation (h : Chosen s ω x R) (hs : 2 ≤ spatialWidth s) :
    MarkedRows.variation n (fun j => x j / (⌊spatialWidth s⌋₊:ℤ)) ≤ 3 * ∑ i, R i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bin_step hs (h.one i) (h.jump i)

theorem Chosen.mean (h : Chosen s ω x R) (i : Fin n) :
    B s (x (i.val+1)-x i.val) ≤ R i*beta s :=
  (reference_lower _ _).trans (h.reference i)

end
end KPZ.MarkedRows
