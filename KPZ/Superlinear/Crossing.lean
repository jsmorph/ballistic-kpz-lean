module

public import KPZ.Superlinear.Linear
public import KPZ.Turns.Sharp

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

open scoped Witness

variable {n : ℕ} {d w : ℤ} {a z C : ℝ}

theorem row_growth (ha : 0 < a) (hz : 1 ≤ z) (hw : 0 < w) (hq : 0 < q)
    (hs : slope q * w ≤ (1+1/z) * a)
    {b : ℝ} (h : RowBound n w (z/a) (z+3) b) (hn : 0 < n) :
    (n:ℝ)*q/a ≤ b := by
  have hz' := zero_lt_one.trans_le hz
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  let t := (z+3)/(z/a*w)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : z/a*t*w = z+3 := by unfold t; field_simp
  have hh : (1+1/z) * slope q ≤ t := by
    unfold t
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (z+1)/a * (slope q * w) := by field_simp
      _ ≤ (z+1)/a * ((1+1/z) * a) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = z+2+1/z := by field_simp; ring
      _ ≤ z+3 := by linarith only [div_le_one hz' |>.mpr hz]
  have he' : |width q| ≤ 1 := by
    rw [abs_of_pos (width_pos hq)]
    exact (width_mem hq.le).2
  rw [← he] at h
  have hv := h.shape hw hn (by positivity) ht he'
  apply le_trans _ hv
  have hg : q/z ≤ profile (width q) + t*width q - speed := by
    have hx := mul_le_mul_of_nonneg_right hh (width_pos hq).le
    rw [mul_assoc,slope,div_mul_cancel₀ _ (width_pos hq).ne'] at hx
    have hl : speed - profile (width q) ≤ q := loss_width_le hq.le
    rw [add_mul,one_mul,one_div,inv_mul_eq_div] at hx
    linarith only [hx,hl]
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ z/a*n))
  exact le_of_eq (by field_simp)

theorem crossing_weight (ha : 0 < a) (hz : 1 ≤ z) (hw : 0 < w) (hq : 0 < q)
    (hd : 0 < d) (hs : slope q * w ≤ (1+1/z)*a) (hC : 0 ≤ C)
    (h : LocalBound n w (z/a) C) (hz' : z/a*speed ≤ 1) (hn : 0 < n)
    (ht : 1+2*C+((z+3)+1)*(d+1)+(z+3)+mass 1 < (n:ℝ)*q/a) :
    ∃ (D : Box) (x y : ℤ), (x+d*w=y ∨ y+d*w=x) ∧
      factor (-(1+((z+3)+1)*d)) < meanFree D n (z/a) {x} {y} := by
  by_contra! hh
  have hz₀ := zero_lt_one.trans_le hz
  exact ht.not_ge (row_growth ha hz hw hq hs
    (Turns.sharp_row h hC hw (by positivity) hz' hd (by positivity) hh) hn)

end
end KPZ.Superlinear
