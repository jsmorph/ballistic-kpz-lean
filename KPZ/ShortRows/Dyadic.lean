module

public import KPZ.ShortRows.Schedule

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Shell

namespace Row

def start (r : ℝ) : Row → ℝ
  | .negOuter => -2*r
  | .negInner => -r
  | .posInner => r/2
  | .posOuter => r

def stop (r : ℝ) : Row → ℝ
  | .negOuter => -r
  | .negInner => -r/2
  | .posInner => r
  | .posOuter => 2*r

def scale (i : Row) (m ℓ : ℕ) : ℝ≥0 := 2^(ℓ-(m+if i.inner then 1 else 0))

theorem scale_large (i : Row) (m : ℕ) : Tendsto (i.scale m) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0) < 2)).comp
    (tendsto_sub_atTop_nat _)

variable {m ℓ : ℕ} (i : Row)

theorem span (h : m+1 ≤ ℓ) :
    ((2^m:ℕ):ℝ)*(i.scale m ℓ:ℝ) = if i.inner then (2:ℝ)^ℓ/2 else (2:ℝ)^ℓ := by
  rw [scale]
  push_cast
  cases hi : i.inner
  · simp only [Bool.false_eq_true,↓reduceIte,add_zero]
    rw [← pow_add,Nat.add_sub_of_le (show m ≤ ℓ by omega)]
  · simp only [↓reduceIte]
    rw [eq_div_iff (by norm_num),← pow_add,← pow_succ,show m + (ℓ-(m+1))+1 = ℓ by omega]

theorem start_int (h : 1 ≤ ℓ) : ∃ k : ℤ, i.start (2^ℓ) = k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ ≠ 0 by omega)
  cases i
  · exact ⟨-2*2^(n+1),by simp [start]⟩
  · exact ⟨-2^(n+1),by simp [start]⟩
  · exact ⟨2^n,by simp [start,pow_succ]⟩
  · exact ⟨2^(n+1),by simp [start]⟩

theorem integral (h : m+3 ≤ ℓ) : Recipe.Integral (i.scale m ℓ) (i.start (2^ℓ)) := by
  refine ⟨i.start_int (by omega),?_⟩
  let n := ℓ-(m+if i.inner then 1 else 0)
  have hn : 2 ≤ n := by unfold n; split <;> omega
  refine ⟨2^(n-2),?_⟩
  change ((2^n:ℝ≥0):ℝ) = _
  push_cast
  rw [show 4 = (2:ℝ)^2 by norm_num,← pow_add,Nat.add_sub_of_le hn]

theorem cover {q : Tile} (h : 1 ≤ ℓ)
    (hq : ⌊i.start (2^ℓ)⌋ ≤ q.1 ∧ q.1 < ⌈i.stop (2^ℓ)⌉) :
    q ∈ region ℓ ∪ region (ℓ+1) ∧ q ∈ Shell.band (2^(ℓ+1)) ∧
      (q ∈ Shell.band (2^ℓ) ↔ i.inner = true) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ ≠ 0 by omega)
  rw [region_succ (n+1),region_succ n]
  have ht : (2:ℝ)^(n+1)/2 = 2^n := by simp [pow_succ]
  have hm : -(2:ℝ)^(n+1)/2 = -2^n := by rw [neg_div,ht]
  have hd : (2:ℝ)*2^(n+1) = 2^(n+1+1) := (pow_succ' 2 _).symm
  have hb (k : ℕ) : (2:ℝ)^k = (↑((2:ℤ)^k):ℝ) := by simp
  have hc := pow_nonneg (by decide : (0:ℤ) ≤ 2) n
  cases i <;> simp only [start,stop,ht,hm,neg_mul,hd] at hq <;>
    simp only [hb,← Int.cast_neg,Int.floor_intCast,Int.ceil_intCast] at hq <;>
    simp only [Shell.band,Set.mem_union,Set.mem_sdiff,Set.mem_ofPred_eq,inner,Nat.cast_pow,
      Nat.cast_ofNat,Bool.false_eq_true,pow_succ (2:ℤ),iff_true,iff_false] at * <;> omega

theorem separate {j : Row} {q : Tile} (h : 1 ≤ ℓ)
    (hi : ⌊i.start (2^ℓ)⌋ ≤ q.1 ∧ q.1 < ⌈i.stop (2^ℓ)⌉)
    (hj : ⌊j.start (2^ℓ)⌋ ≤ q.1 ∧ q.1 < ⌈j.stop (2^ℓ)⌉) : i = j := by
  have ht := (i.cover h hi).2.2.symm.trans (j.cover h hj).2.2
  have hz : (0:ℝ) ≤ 2^ℓ := by positivity
  cases i <;> cases j <;> first | rfl | simp [inner] at ht
  all_goals
    have hn : ⌈-(2:ℝ)^ℓ⌉ ≤ 0 := Int.ceil_nonpos.mpr (neg_nonpos.mpr hz)
    have hp : 0 ≤ ⌊(2:ℝ)^ℓ⌋ := Int.floor_nonneg.mpr hz
    have hn' : ⌈-(2:ℝ)^ℓ/2⌉ ≤ 0 := Int.ceil_nonpos.mpr (by linarith)
    have hp' : 0 ≤ ⌊(2:ℝ)^ℓ/2⌋ := Int.floor_nonneg.mpr (by linarith)
    simp only [start,stop] at hi hj
    omega

end Row

end
end KPZ.ShortRows
