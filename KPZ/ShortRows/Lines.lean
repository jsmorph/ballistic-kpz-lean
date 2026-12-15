module

public import KPZ.ShortRows.Layout

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration
namespace Layout

variable {ι : Type} (A : Layout) (d : Data ι A.r A.D A.δ)

def pos (i : ι) (j : ℕ) : ℝ :=
  ((A.n-j)*d.start i+j*(d.stop i:ℝ))/A.n

def site (i : ι) (j : ℕ) : ℤ := ⌊A.pos d i j⌋

def endPt (i : ι) (j : ℕ) : Point := ⟨A.cut j,A.site d i j⟩

theorem pos_zero (i : ι) : A.pos d i 0 = d.start i := by
  rw [pos,div_eq_iff A.n_pos.ne']
  push_cast
  ring

theorem pos_last (i : ι) : A.pos d i A.K = d.stop i := by
  rw [pos,div_eq_iff A.n_pos.ne']
  unfold n
  ring

theorem first_site (i : ι) : A.site d i 0 = d.start i := by
  rw [site,pos_zero,Int.floor_intCast]

theorem last_site (i : ι) : A.site d i A.K = d.stop i := by
  rw [site,pos_last,Int.floor_intCast]

theorem near_site (i : ι) (j : ℕ) : |(A.site d i j:ℝ)-A.pos d i j| ≤ 1 := by
  unfold site
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (A.pos d i j)],
    by linarith [Int.floor_le (A.pos d i j)]⟩

theorem pos_le (i : ι) {j : ℕ} (hj : j ≤ A.K) : |A.pos d i j| ≤ A.D*A.W := by
  rw [pos,abs_div,abs_of_pos A.n_pos,div_le_iff₀ A.n_pos]
  have hc : 0 ≤ A.n-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  linarith! only [mul_le_mul_of_nonneg_left (d.start_le i) hc,
    mul_le_mul_of_nonneg_left (d.stop_le i) (Nat.cast_nonneg j)]

theorem line_diff (i : ι) {j k : ℕ} (hj : j ≤ k) :
    |A.pos d i k - A.pos d i j| * A.n ≤ ((k:ℝ)-j)*(2*A.D*A.W) := by
  have hn : 0 ≤ (k:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  have he : (A.pos d i k - A.pos d i j)*A.n = ((k:ℝ)-j)*((d.stop i:ℝ)-d.start i) := by
    rw [pos,pos,← sub_div,div_mul_cancel₀ _ A.n_pos.ne']
    ring
  rw [← abs_of_pos A.n_pos,← abs_mul,he,abs_mul,abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_left _ hn
  exact (abs_sub _ _).trans (by linarith! only [d.start_le i,d.stop_le i])

theorem line_step (i : ι) {j k : ℕ} (hj : j ≤ k) :
    |A.pos d i k - A.pos d i j| ≤ ((k:ℝ)-j)*A.R := by
  have hn : 0 ≤ (k:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  apply le_of_mul_le_mul_right _ A.n_pos
  exact (A.line_diff d i hj).trans (by linarith! only [mul_le_mul_of_nonneg_left A.drift hn])

theorem line_next (i : ι) (j : ℕ) : |A.pos d i (j+1) - A.pos d i j| ≤ A.R := by
  simpa using A.line_step d i (Nat.le_succ j)

theorem separated {i l : ι} (h : i ≠ l) {j : ℕ} (hj : j ≤ A.K) :
    A.δ*A.W ≤ |A.pos d i j - A.pos d l j| := by
  have hg {x z : ι} (hs : (d.start x:ℝ) + A.δ*A.W ≤ d.start z)
      (ht : (d.stop x:ℝ) + A.δ*A.W ≤ d.stop z) :
      A.pos d x j + A.δ*A.W ≤ A.pos d z j := by
    rw [pos,pos,div_add' _ _ _ A.n_pos.ne',div_le_div_iff_of_pos_right A.n_pos]
    linarith only [mul_le_mul_of_nonneg_left hs
      (sub_nonneg.mpr (show (j:ℝ) ≤ A.n from Nat.cast_le.mpr hj)),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg j)]
  rcases d.order i l h with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact le_trans (by linarith only [hg hs ht]) (neg_le_abs _)
  · exact le_trans (by linarith only [hg hs ht]) (le_abs_self _)

/-- A contact records a decision in a prescribed panel, on the stated line,
together with a cut immediately before or after that decision. -/
structure Node where
  pt : Point
  panel : ℕ
  label : ι
  valid : panel < A.K
  first : A.front panel ≤ pt.time
  last : pt.time ≤ A.back panel
  near : |(pt.site:ℝ)-A.pos d label panel| ≤ A.R

variable {A d}

theorem Node.bounded (x : A.Node d) : |(x.pt.site:ℝ)| ≤ A.D*A.W + A.R :=
  by linarith only [A.pos_le d x.label x.valid.le,
    (abs_sub_abs_le_abs_sub _ _).trans x.near]

theorem Node.mem (x : A.Node d) : x.pt.site ∈ A.box := by
  rw [A.mem_box]
  linarith only [x.bounded,A.R_le]

theorem Node.order {x y : A.Node d} (h : x.pt.time ≤ y.pt.time) : x.panel ≤ y.panel :=
  A.ordered (x.first.trans (h.trans y.last))

theorem Node.different {x y : A.Node d} (h : x.pt.time ≤ y.pt.time) (hl : x.label ≠ y.label) :
    A.δ*A.W ≤ |(y.pt.site:ℝ)-x.pt.site| + ((y.panel:ℝ)-x.panel+2)*A.R := by
  apply (A.separated d hl x.valid.le).trans
  have h₁ := abs_le.mp x.near
  have h₂ := abs_le.mp y.near
  have h₃ := abs_le.mp (A.line_step d y.label (Node.order h))
  exact abs_le.mpr ⟨by linarith [le_abs_self ((y.pt.site:ℝ)-x.pt.site)],
    by linarith [neg_le_abs ((y.pt.site:ℝ)-x.pt.site)]⟩

end Layout

end
end KPZ.ShortRows
