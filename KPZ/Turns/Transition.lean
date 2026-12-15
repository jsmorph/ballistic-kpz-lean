module

public import KPZ.Turns.Tight

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {n : ℕ} {i j d w : ℤ} {C z θ B L u : ℝ}

def charge (C L θ : ℝ) (d : ℤ) := 2+2*C+L+mass 1+(θ+1)*d

theorem tail_entry (h : LocalBound n w z C) (hC : 0 ≤ C)
    (hw : 0 < w) (hz : 0 ≤ z) (hz' : z*speed ≤ 1) (hd : 0 < d)
    (hL : 0 ≤ L) (hθ : L+mass 1+C+1 ≤ θ) (hb : charge C L θ d ≤ B)
    (ha : LineBound n (d*w) z B) (D : Box) (hj : j ≠ i+d) :
    rate θ i j * meanFixed D n z (cell w i) (cell w j) ≤
      factor (θ*d-L-mass 1-|(j:ℝ)-((i+d:ℤ):ℝ)|) := by
  rw [rate,Int.cast_add]
  apply (mul_le_mul_right (meanFixed_le_free _ _ _ _ _) _).trans
  have hm := mass_nonneg 1
  rcases lt_or_gt_of_ne hj with hj|hj
  · apply (mul_le_mul_right (h D _ _) _).trans
    have h₀ : (j:ℝ)+1 ≤ i+d := by exact_mod_cast (show j+1 ≤ i+d by omega)
    rw [← factor_add,abs_of_nonpos (by linarith)]
    apply factor_mono
    linarith only [mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ θ-1 by linarith),hθ]
  let k := ⌊((j:ℝ)-i-1)/d⌋₊
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₀ : (i:ℝ)+d+1 ≤ j := by exact_mod_cast (show i+d+1 ≤ j by omega)
  have hk : (k:ℝ)*d ≤ (j:ℝ)-i-1 := (le_div_iff₀ hd').mp (Nat.floor_le
    (div_nonneg (by linarith) hd'.le))
  have hk' : (j:ℝ)-i-1 < ((k:ℝ)+1)*d := (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one _)
  have he : i+1+k*d ≤ j := by
    exact_mod_cast (show (i:ℝ)+1+k*d ≤ j by linarith)
  have he' : j ≤ i+(k+1:ℤ)*d := by
    have he₁ : j-i-1 < (k+1:ℤ)*d := by exact_mod_cast hk'
    omega
  have he₁ : (j:ℝ) ≤ i+(k+1:ℝ)*d := by exact_mod_cast he'
  have hk₀ : 1 ≤ (k:ℝ) := by
    have hk₁ : 0 < k := by by_contra! hk₁; simp [Nat.eq_zero_of_le_zero hk₁] at hk'; linarith
    exact_mod_cast hk₁
  apply (mul_le_mul_right (h.separated hw hz hz' hd ha (Or.inl he)) _).trans
  rw [← factor_add,abs_of_nonneg (by linarith)]
  apply factor_mono
  unfold charge at hb
  linarith only [mul_le_mul_of_nonneg_left he₁ (show 0 ≤ θ+1 by linarith),
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hk₀ (show 0 ≤ 1+2*C+L+mass 1 by positivity)]

theorem reserve (hu : 0 < u) :
    ∃ L : ℝ, 0 ≤ L ∧ factor (-(2*u))+factor (-L) ≤ factor (-u) := by
  let x := exp (-u)-exp (-(2*u))
  have hx : 0 < x := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  refine ⟨max 0 (-log x),le_max_left _ _,?_⟩
  unfold factor
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h : exp (-max 0 (-log x)) ≤ x := by
    rw [← le_log_iff_exp_le hx]
    linarith only [le_max_right 0 (-log x)]
  unfold x at h
  linarith

theorem tight_of_small (h : LocalBound n w z C) (hC : 0 ≤ C)
    (hw : 0 < w) (hz : 0 ≤ z) (hz' : z*speed ≤ 1) (hd : 0 < d)
    (hL : 0 ≤ L) (hθ : L+mass 1+C+1 ≤ θ) (hb : charge C L θ d ≤ B)
    (ha : LineBound n (d*w) z B)
    (hu : factor (-(2*u))+factor (-L) ≤ factor (-u))
    (hh : ∀ (D : Box) (i : ℤ), meanFixed D n z (cell w i) (cell w (i+d)) ≤ factor (-(2*u))) :
    Tight n w z θ (θ*d-u) := by
  intro D i
  let f := fun j : ℤ => rate θ i j * meanFixed D n z (cell w i) (cell w j)
  let g := fun j : ℤ => if j=i+d then 0 else f j
  have hg : (∑' j, g j) ≤ factor (θ*d-L) := by
    rw [← sub_add_cancel (θ*d-L) (mass 1)]
    apply row_sum (i+d) zero_lt_one
    intro j
    dsimp only [g,f]
    split
    · exact zero_le
    rw [one_mul]
    exact tail_entry h hC hw hz hz' hd hL hθ hb ha D (by assumption)
  apply le_trans (b := ∑' j, ((if j=i+d then f (i+d) else 0) + g j))
  · apply tsum_le_tsum
    intro j
    by_cases hj : j=i+d <;> simp [hj,g,f]
  rw [tsum_add,tsum_ite_eq]
  apply le_trans (add_le_add (mul_le_mul_right (hh D i) _) hg)
  unfold rate
  rw [Int.cast_add,show (i:ℝ)+d-i=d by ring,sub_eq_add_neg,sub_eq_add_neg,
    factor_add,factor_add,← mul_add]
  exact mul_le_mul_right hu _

end
end KPZ.Turns
