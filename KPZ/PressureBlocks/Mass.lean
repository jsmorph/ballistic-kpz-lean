module

public import KPZ.PressureBlocks.Lines

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness Real
open scoped Witness

def mass (a : ℝ) := ∑' j : ℤ, exp (-(a*|(j:ℝ)|))

theorem mass_nonneg (a : ℝ) : 0 ≤ mass a := tsum_nonneg fun _ => (exp_pos _).le

def threshold (d : ℤ) := 12 + 2 * mass (1/(d:ℝ))

theorem threshold_pos (d : ℤ) : 0 < threshold d := by
  rw [threshold]
  linarith [mass_nonneg (1/(d:ℝ))]

theorem row_sum {a b : ℝ} {f : ℤ → ℝ≥0∞} (i : ℤ) (ha : 0 < a)
    (h : ∀ j : ℤ, f j ≤ factor (b-a*|(j:ℝ)-i|)) : (∑' j, f j) ≤ factor (b+mass a) := by
  apply le_trans (b := ∑' j : ℤ, factor b * factor (-(a*|((j-i:ℤ):ℝ)|)))
  · apply tsum_le_tsum
    intro j
    dsimp only
    rw [← factor_add,Int.cast_sub,← sub_eq_add_neg]
    exact h j
  rw [ENNReal.tsum_mul_left,factor_add]
  apply mul_le_mul_right
  have he := (Equiv.subRight i).tsum_eq (fun j : ℤ => factor (-(a*|(j:ℝ)|)))
  rw [show (∑' j : ℤ, factor (-(a*|((j-i:ℤ):ℝ)|))) =
      ∑' j : ℤ, factor (-(a*|(j:ℝ)|)) from he]
  unfold factor
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (summable_exp_abs ha)]
  exact ENNReal.ofReal_le_ofReal (show mass a ≤ exp (mass a) by linarith [add_one_le_exp (mass a)])

variable {n : ℕ} {w d : ℤ} {z : ℝ}

theorem LocalBound.fixed_large (h : LocalBound n w z) (hw : 0 < w) (hn : 0 < n)
    (hz : 0 ≤ z) (hz' : z*speed ≤ 1) (hd : 0 < d) (ha : LineBound n (d*w) z) :
    ∃ (D : Box) (i j : ℤ), factor (-threshold d) <
      meanFixed D n z (cell w i) (cell w j) := by
  by_contra! hh
  suffices hb : RowBound n w z 0 (-1) by linarith [hb.nonnegative hw hn hz]
  let a := 1/(d:ℝ)
  have ha' : 0 < a := by unfold a;positivity
  intro D i
  apply le_trans (b := factor ((-1-mass a)+mass a))
  · apply row_sum i ha'
    intro j
    rw [bill,zero_mul,factor_zero,one_mul]
    have he : (0:ℝ) ≤ a*|(j:ℝ)-i| := by positivity
    have ht : threshold d = 12+2*mass a := rfl
    rcases le_total (-threshold d) (-1-mass a-a*|(j:ℝ)-i|) with h₁|h₁
    · exact (hh D i j).trans (factor_mono h₁)
    apply (h.decay hw hz hz' hd ha D i j).trans
    apply factor_mono
    change 9-3*a*|(j:ℝ)-i| ≤ _
    linarith only [h₁,he,ht]
  rw [sub_add_cancel]

theorem LocalBound.horizontal (h : LocalBound n w z) (hw : 0 < w)
    (hz : 0 ≤ z) (hz' : z*speed ≤ 1) (ha : LineBound n w z) :
    RowBound n w z 1 (10+mass 1) := by
  intro D i
  apply row_sum i zero_lt_one
  intro j
  have ha' : LineBound n (1*w) z := by simpa
  refine (mul_le_mul_right (h.decay hw hz hz' one_pos ha' D i j) _).trans ?_
  rw [bill,← factor_add,Int.cast_one,div_one]
  exact factor_mono (by linarith [le_abs_self ((j:ℝ)-i),abs_nonneg ((j:ℝ)-i)])

theorem LocalBound.crossing (h : LocalBound n w z) (hw : 0 < w) (hn : 0 < n)
    (hz : 0 < z) (hz' : z*speed ≤ 1) {v : ℝ} (hv : |v| ≤ 1)
    (ht : (w:ℝ)*(10+mass 1+z*n*(speed-profile v)) < n*v) :
    ∃ (D : Box) (x y : ℤ), (x+w=y ∨ y+w=x) ∧ factor (-4) < meanFree D n z {x} {y} := by
  by_contra! hh
  have ha : LineBound n w z := hh
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  let p := 1/(z*w)
  have hp : 0 < p := by unfold p;positivity
  have he : z*p*w=1 := by unfold p;field_simp
  have hr : RowBound n w z (z*p*w) (10+mass 1) := by
    rw [he]
    exact h.horizontal hw hz.le hz' ha
  have hs := hr.shape hw hn hz.le hp.le hv
  linarith only [ht,mul_le_mul_of_nonneg_left hs hw'.le,
    congrArg (fun a : ℝ => a*n*v) he]

end
end KPZ.PressureBlocks
