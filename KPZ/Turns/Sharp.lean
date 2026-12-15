module

public import KPZ.PressureBlocks.Sublinear

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open PressureBlocks Real
open scoped Witness

variable {n k : ℕ} {w d i j x l : ℤ} {z C b θ : ℝ} {D : Box}

theorem sharp_row (h : LocalBound n w z C) (hC : 0 ≤ C) (hw : 0 < w) (hz : 0 ≤ z)
    (hz' : z*speed ≤ 1) (hd : 0 < d) (hθ : 0 ≤ θ)
    (ha : LineBound n (d*w) z (1+(θ+1)*d)) :
    RowBound n w z θ (1+2*C+(θ+1)*(d+1)+θ+mass 1) := by
  intro D i
  apply row_sum i zero_lt_one
  intro j
  rw [bill]
  apply (mul_le_mul_right (meanFixed_le_free _ _ _ _ _) _).trans
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  by_cases he : i = j
  · subst j
    apply (mul_le_mul_right (h D _ _) _).trans
    rw [← factor_add,sub_self,abs_zero]
    exact factor_mono (by nlinarith)
  have he₁ : 1 ≤ |(j:ℝ)-i| := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |j-i| by rw [abs_eq_max_neg];omega)
  let k := ⌊(|(j:ℝ)-i|-1)/d⌋₊
  have hk : (k:ℝ)*d ≤ |(j:ℝ)-i|-1 :=
    (le_div_iff₀ hd₀).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr he₁) hd₀.le))
  rw [← Int.cast_sub,← Int.cast_abs] at hk
  have hs : (k:ℤ)*d ≤ |j-i|-1 := by exact_mod_cast hk
  apply (mul_le_mul_right (h.separated hw hz hz' hd ha (k := k)
    (by rw [abs_eq_max_neg] at hs;omega : i+1+k*d ≤ j ∨ j+1+k*d ≤ i)) _).trans
  rw [← factor_add]
  apply factor_mono
  have hh : |(j:ℝ)-i|-1 < ((k:ℝ)+1)*d :=
    (div_lt_iff₀ hd₀).mp (Nat.lt_floor_add_one _)
  linarith only [mul_lt_mul_of_pos_left hh (by positivity : 0 < θ+1),
    mul_le_mul_of_nonneg_left (le_abs_self ((j:ℝ)-i)) hθ]

theorem sharp_crossing (h : LocalBound n w z C) (hC : 0 ≤ C) (hw : 0 < w) (hn : 0 < n)
    (hz : 0 < z) (hz' : z*speed ≤ 1) (hd : 0 < d) (hθ : 0 ≤ θ)
    {v : ℝ} (hv : |v| ≤ 1) (ht : ((d:ℝ)+3)*w ≤ n*v)
    (hθ' : 2+2*C+d+mass 1+z*n*(speed-profile v) < θ) :
    ∃ (D : Box) (x y : ℤ), (x+d*w=y ∨ y+d*w=x) ∧
      factor (-(1+(θ+1)*d)) < meanFree D n z {x} {y} := by
  by_contra! hh
  have hrow := sharp_row h hC hw hz.le hz' hd hθ hh
  let p := θ/(z*w)
  have hw₀ : 0 < (w:ℝ) := by exact_mod_cast hw
  have hp : 0 ≤ p := by unfold p; positivity
  have he : z*p*w = θ := by unfold p; field_simp
  have hs := (show RowBound n w z (z*p*w) (1+2*C+(θ+1)*(d+1)+θ+mass 1)
    by rw [he]; exact hrow).shape hw hn hz.le hp hv
  linarith only [hs,hθ',mul_le_mul_of_nonneg_left ht (mul_nonneg hz.le hp),
    congrArg (· * ((d:ℝ)+3)) he]

end
end KPZ.Turns
