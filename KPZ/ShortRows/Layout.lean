module

public import KPZ.ShortRows.Reach

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Response Response.Coordinates Response.Coordinates.Band

/-- Physical distances, gains and the number of panels.  L bounds the loss on
a connector, B and F bound the gains in a panel altered at the two levels. -/
structure Layout where
  r : ℝ≥0
  s : ℝ≥0
  u : ℝ
  K : ℕ
  D : ℝ
  δ : ℝ
  H : ℝ
  e : ℝ
  L : ℝ
  B : ℝ
  F : ℝ
  q : ℝ
  R : ℝ
  panels : 1 ≤ K
  duration : 0 < s
  span : K*(s:ℝ) ≤ r
  size : 2 ≤ D
  separation : 0 < δ
  gap : δ ≤ 1
  threshold : D+1 ≤ H
  tolerance : 0 < e
  fine : 20*e ≤ δ
  loss : 0 < L
  low : 10*L ≤ B
  high : 20*B ≤ F
  price : 0 < q
  close : 0 < R
  cheap : q*R ≤ L
  drift : 2*D*spatialWidth r ≤ K*R
  small : 20*R ≤ e*spatialWidth r
  penalty : (20+10*D+2*H)*beta r ≤ δ*q*spatialWidth r
  error : 100*F ≤ e*beta r
  large : 100*(H+D+1)*(D+1)*beta r ≤ e*B*K

namespace Layout

variable (A : Layout)

abbrev W := spatialWidth A.r
abbrev Z := beta A.r
abbrev n : ℝ := A.K

def cut (j : ℕ) := row A.u A.s j
def front (j : ℕ) := A.cut j + A.s/4
def back (j : ℕ) := A.cut j + 3*A.s/4
def box := window 0 ⌊(A.D+1)*A.W⌋₊
def saving := 4*A.B*A.n/A.Z

theorem n_pos : 0 < A.n := Nat.cast_pos.mpr A.panels

theorem s_pos : 0 < (A.s:ℝ) := NNReal.coe_pos.mpr A.duration

theorem r_pos : 0 < A.r :=
  NNReal.coe_pos.mp ((mul_pos A.n_pos A.s_pos).trans_le A.span)

theorem W_pos : 0 < A.W := spatialWidth_pos A.r_pos

theorem Z_pos : 0 < A.Z := beta_pos _

theorem D_pos : 0 < A.D := by linarith [A.size]

theorem H_pos : 0 < A.H := by linarith [A.size,A.threshold]

theorem e_le : A.e ≤ 1 := by linarith [A.fine,A.gap]

theorem B_pos : 0 < A.B := by linarith [A.low,A.loss]

theorem F_pos : 0 < A.F := by linarith [A.high,A.B_pos]

theorem R_le : A.R ≤ A.W := by
  linarith [A.close,A.small,mul_le_mul_of_nonneg_right A.e_le A.W_pos.le]

theorem F_le : 100*A.F ≤ A.Z :=
  A.error.trans (mul_le_of_le_one_left A.Z_pos.le A.e_le)

theorem big : (A.H+A.D+1)*A.Z ≤ A.B*A.n := by
  have hi := mul_le_of_le_one_left (mul_pos A.B_pos A.n_pos).le A.e_le
  have hh := mul_pos (show 0 < A.H+A.D+1 by linarith [A.H_pos,A.D_pos]) A.Z_pos
  linarith! only [hi,A.large,hh, mul_le_mul_of_nonneg_right A.size hh.le]

theorem enough : 10*A.H ≤ A.saving := by
  rw [saving,le_div_iff₀ A.Z_pos]
  have hi := mul_le_of_le_one_left (mul_pos A.B_pos A.n_pos).le A.e_le
  have hh := mul_pos (show 0 < A.H+A.D+1 by linarith [A.H_pos,A.D_pos]) A.Z_pos
  linarith! only [hi,A.large,hh, mul_le_mul_of_nonneg_right A.size hh.le,
    mul_pos A.D_pos A.Z_pos,A.Z_pos]

theorem mem_box {i : ℤ} : i ∈ A.box ↔ |(i:ℝ)| ≤ (A.D+1)*A.W := by
  rw [box,mem_window,sub_zero]
  have h := mul_nonneg (by linarith [A.D_pos] : 0 ≤ A.D+1) A.W_pos.le
  simpa using (Nat.le_floor_iff h : i.natAbs ≤ ⌊(A.D+1)*A.W⌋₊ ↔
      (i.natAbs:ℝ) ≤ (A.D+1)*A.W)

theorem cut_zero : A.cut 0 = A.u := by simp [cut,row]

theorem cut_mono : Monotone A.cut := row_mono A.u A.s_pos.le

theorem cut_add (j : ℕ) : A.cut (j+1) = A.cut j + A.s := by
  simp [cut,row,add_mul,add_assoc]

theorem begins (j : ℕ) : A.cut j < A.front j := by
  unfold front
  linarith [A.s_pos]

theorem middle (j : ℕ) : A.front j ≤ A.back j := by
  unfold front back
  linarith [A.s_pos]

theorem ends (j : ℕ) : A.back j < A.cut (j+1) := by
  rw [cut_add,back]
  linarith [A.s_pos]

theorem ordered {i j : ℕ} (h : A.front i ≤ A.back j) : i ≤ j := by
  by_contra! hh
  exact (A.begins i).not_ge (h.trans ((A.ends j).le.trans (A.cut_mono hh)))

end Layout

end
end KPZ.ShortRows
