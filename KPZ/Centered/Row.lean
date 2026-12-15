module

public import KPZ.Centered.Offer

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Fields.Contact PressureBlocks PressureBlocks.Dyad Real

variable {a c C u d : ℝ} {t : ℝ≥0} {n : ℕ} {w i j : ℤ}

def multiplier (C c : ℝ) := 2*C+42+mass (c/2)

def threshold (C c a u d : ℝ) (i j : ℤ) :=
  a/4 * (c/2 * |(j:ℝ)-i| - (u+multiplier C c*d))

def overdrawn (t : ℝ≥0) (C c a u d : ℝ) (w i : ℤ) : Set Slice :=
  ⋃ j : ℤ, offers t (cell w i) (cell w j) (threshold C c a u d i j)

theorem row_decay (ht : t ≤ n) (ht' : (n:ℝ) ≤ t+1) (ha : 1 ≤ a)
    (hc : 0 < c) (hd : 1 ≤ d) (h : Decay n w (4/a) (2*C*d) c) (i : ℤ) (u : ℝ) :
    (clocks t).real (overdrawn t C c a u d w i) ≤ exp (-u-2*d) := by
  have ha₀ := zero_lt_one.trans_le ha
  have h₁ : clocks t (overdrawn t C c a u d w i) ≤ factor (-u-2*d) := by
    rw [show -u-2*d = (-u-2*d-mass (c/2)) + mass (c/2) by ring]
    apply (measure_iUnion_le _).trans
    apply row_sum i (half_pos hc)
    intro j
    apply (duration_offers (by positivity : 0 ≤ 4/a) ht ht' (fun D => h D i j) _).trans
    apply factor_mono
    rw [threshold,mul_add,show 4/a*(a/4*(c/2*|(j:ℝ)-i|-(u+multiplier C c*d))) =
      c/2*|(j:ℝ)-i|-(u+multiplier C c*d) by field_simp]
    have he : 4/a*10 ≤ 40 := by rw [div_mul_eq_mul_div,div_le_iff₀ ha₀];linarith
    unfold multiplier
    linarith only [he,hd,le_mul_of_one_le_right (mass_nonneg (c/2)) hd]
  simpa [measureReal_def,factor,ENNReal.toReal_ofReal (exp_pos _).le] using
    ENNReal.toReal_mono (show factor (-u-2*d) ≠ ∞ from ENNReal.ofReal_ne_top) h₁

theorem cell_separation {x y : ℤ} {W : ℝ} (hw : 0 < w) (hw' : (w:ℝ) ≤ W)
    (hx : x ∈ cell w i) (hy : y ∈ cell w j) :
    |(y:ℝ)-x| ≤ W*(|(j:ℝ)-i|+1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hw' (add_nonneg (abs_nonneg _) zero_le_one))
  have hw₀ : 0 ≤ (w:ℝ) := by positivity
  rw [abs_le]
  constructor
  · have h := cell_move hy hx
    linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs ((j:ℝ)-i)) hw₀]
  exact (cell_move hx hy).trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_abs_self _) le_rfl) hw₀)

theorem index_bound {x : ℤ} {W D : ℝ} (hD : 1 ≤ D) (hd : 1 ≤ d) (hw : 0 < w)
    (hW : W ≤ d*(2*w)) (hx : |(x:ℝ)| ≤ D*W) :
    x/w ∈ band 0 (3*D*d) := by
  rw [mem_band,sub_zero]
  apply le_of_mul_le_mul_left _ (show 0 < (w:ℝ) by positivity)
  have hp := zero_le_one.trans hD
  have hq : 1 ≤ D*d := one_le_mul_of_one_le_of_one_le hD hd
  have hu := (cell_index hw x).1
  have hl := (cell_index hw x).2
  have h₁ : ((x/w:ℤ):ℝ)*w ≤ x := by exact_mod_cast hu
  have h₂ : (x:ℝ) < (((x/w:ℤ):ℝ)+1)*w := by exact_mod_cast hl
  have hv := hx.trans (mul_le_mul_of_nonneg_left hW hp)
  have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ (w:ℝ) by positivity)
  rcases le_total 0 (((x/w:ℤ):ℝ)) with h|h
  · rw [abs_of_nonneg h]
    linarith only [h₁,hv,hm,show 0 < (w:ℝ) by positivity,le_abs_self (x:ℝ)]
  rw [abs_of_nonpos h]
  linarith only [h₂,hv,hm,neg_le_abs (x:ℝ)]

end
end KPZ.Centered
