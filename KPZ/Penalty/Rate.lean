module

public import KPZ.Penalty.Mean
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set

/-- A fraction `a*n` of a unit interval uses copies of the block `(n,x)`.
The remaining time covers the displacement from `a*x` to `u`. -/
structure Fits (u : ℝ) (n : ℕ) (x : ℤ) (a : ℝ) : Prop where
  endpoint : x.natAbs ≤ n
  nonneg : 0 ≤ a
  room : |u-a*x| + a*n ≤ 1

def rates (Λ : ℕ) (u : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x : ℤ) (a : ℝ), Fits u n x a ∧ r = a * shiftedMean Λ n x}

def rate (Λ : ℕ) (u : ℝ) := sSup (rates Λ u)

variable {Λ m n : ℕ} {x y : ℤ} {u v a b : ℝ}

theorem abs_cast_iff : |(x : ℝ)| ≤ n ↔ x.natAbs ≤ n := by
  have h : (x.natAbs : ℝ) = |(x:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← h,Nat.cast_le]

theorem Fits.at_endpoint (hx : x.natAbs ≤ n) (hn : 0 < n) :
    Fits ((x:ℝ)/n) n x (1/(n:ℝ)) := by
  refine ⟨hx,by positivity,?_⟩
  rw [one_div,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),mul_comm _ (x:ℝ),← div_eq_mul_inv]
  simp

theorem Fits.bound (h : Fits u n x a) : a*n ≤ 1 := by
  linarith [h.room,abs_nonneg (u-a*x)]

theorem Fits.in_range (h : Fits u n x a) : |u| ≤ 1 := by
  have ht := abs_sub_le u (a*x) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg h.nonneg] at ht
  linarith [h.room,mul_le_mul_of_nonneg_left (abs_cast_iff.mpr h.endpoint) h.nonneg]

theorem reduce_fraction (hx : x.natAbs ≤ n) (ha : b ≤ a) (u : ℝ) :
    |u-b*x| + b*n ≤ |u-a*x| + a*n := by
  have ht := abs_sub_le u (a*x) (b*x)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha)] at ht
  linarith [mul_le_mul_of_nonneg_left (abs_cast_iff.mpr hx) (sub_nonneg.mpr ha)]

theorem Fits.reduce (h : Fits u n x a) (hb : 0 ≤ b) (ha : b ≤ a) : Fits u n x b :=
  ⟨h.endpoint,hb,(reduce_fraction h.endpoint ha u).trans h.room⟩

theorem Fits.flip (h : Fits u n x a) : Fits (-u) n (-x) a := by
  refine ⟨by simpa using h.endpoint,h.nonneg,?_⟩
  rw [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact h.room

theorem rates_nonempty (Λ : ℕ) (hu : |u| ≤ 1) : 0 ∈ rates Λ u :=
  ⟨0,0,0,⟨by simp,le_rfl,by simpa⟩,by simp⟩

theorem rates_upper (Λ : ℕ) (u : ℝ) : 1+(Λ:ℝ) ∈ upperBounds (rates Λ u) := by
  rintro _ ⟨n,x,a,h,rfl⟩
  apply (mul_le_mul_of_nonneg_left (shifted_bounds Λ n x).2 h.nonneg).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) h.bound

theorem le_rate (Λ : ℕ) (h : Fits u n x a) : a*shiftedMean Λ n x ≤ rate Λ u :=
  le_csSup ⟨_,rates_upper Λ u⟩ ⟨n,x,a,h,rfl⟩

theorem rate_nonneg (Λ : ℕ) (hu : |u| ≤ 1) : 0 ≤ rate Λ u :=
  le_csSup ⟨_,rates_upper Λ u⟩ (rates_nonempty Λ hu)

theorem rate_upper (Λ : ℕ) (hu : |u| ≤ 1) : rate Λ u ≤ 1+Λ :=
  csSup_le ⟨_,rates_nonempty Λ hu⟩ (rates_upper Λ u)

theorem rate_even (Λ : ℕ) (u : ℝ) : rate Λ (-u) = rate Λ u := by
  have h (v : ℝ) : rates Λ v ⊆ rates Λ (-v) := by
    rintro _ ⟨n,x,a,hx,rfl⟩
    exact ⟨n,-x,a,hx.flip,by simp [shiftedMean,mean_even]⟩
  exact congrArg sSup (Set.Subset.antisymm (by simpa using h (-u)) (h u))

theorem shifted_le_rate (Λ : ℕ) (hn : 0 < n) (hx : x.natAbs ≤ n) :
    shiftedMean Λ n x ≤ rate Λ ((x:ℝ)/n) * n := by
  rw [← div_le_iff₀ (by positivity : (0:ℝ) < n)]
  simpa only [div_mul_eq_mul_div,one_mul] using le_rate Λ (Fits.at_endpoint hx hn)

theorem rate_bound {d r : ℝ} (hu : |u| ≤ 1) (hd : 0 ≤ d)
    (h : ∀ n x a, Fits u n x a → d*(a*shiftedMean Λ n x) ≤ r) :
    d*rate Λ u ≤ r := by
  rcases hd.eq_or_lt with he|he
  · simpa [← he] using h 0 0 0 ⟨by simp,le_rfl,by simpa⟩
  rw [mul_comm,← le_div_iff₀ he]
  refine csSup_le ⟨_,rates_nonempty Λ hu⟩ ?_
  rintro _ ⟨n,x,a,hx,rfl⟩
  rw [le_div_iff₀ he,mul_comm]
  exact h n x a hx

end
end KPZ.Penalty
