module

public import KPZ.Centered.Thresholds

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {δ L Z C F q p u m : ℝ} {t s : ℝ≥0} {x : ℤ} {n : ℕ}

theorem Split.tube_bound (h : Split δ L Z t x n s) :
    n*(1+Z^2*(B t x+beta t)/beta t) ≤ L^4 := by
  rw [mul_div_assoc,← show L = (B t x+beta t)/beta t from h.price]
  have hL₁ : 1 ≤ L := by linarith [h.large]
  have hL := zero_lt_one.trans_le hL₁
  calc
    _ ≤ L*(1+L*L) := by
      have hZ := h.tube
      have hn := h.count
      gcongr
    _ ≤ L*(L*(L*L)) := by
      have h₁ := one_le_mul_of_one_le_of_one_le hL₁ hL₁
      have h₂ := mul_le_mul_of_nonneg_right h.large (mul_nonneg hL.le hL.le)
      exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) hL.le
    _ = _ := by ring

theorem Split.layout (h : Split δ L Z t x n s) (hw : Wide s) (hx : |(x:ℝ)| ≤ t/2)
    (hm : Thresholds q p Z u m) (hC : 1 ≤ C) (hF : 1 ≤ F) (hZ : C*(F+2+C)+1 ≤ Z) :
    Layout n s t x C (L^4) (2*m) (F*(2*m)^q*(B t x+beta t)) (Z^2*(B t x+beta t)) := by
  have hc := zero_lt_one.trans_le hC
  have hf := zero_lt_one.trans_le hF
  have hz := zero_lt_one.trans_le h.gain
  have h₁ := hm.lower.trans hm.increase
  have hm₀ := zero_lt_one.trans_le h₁
  have hL : 1 ≤ L := by linarith [h.large]
  have hb := beta_pos t
  have hs := zero_lt_one.trans_le h.full
  have hb' := B_nonneg t x
  have hb₀ := add_pos_of_nonneg_of_pos hb' hb
  have hn : (n:ℝ)*beta s ≤ B t x+beta t := by
    rw [← level_mul,← h.price]
    exact mul_le_mul h.count (beta_mono hs h.le) (beta_pos s).le (zero_le_one.trans hL)
  have he := mul_le_mul_of_nonneg_right hZ (mul_nonneg hz.le hb₀.le)
  have hH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.absolute hf.le) hb₀.le
  have hR := le_mul_of_one_le_left hb₀.le h.gain
  refine ⟨h.partition,le_trans (by norm_num : (1:ℕ) ≤ 2) h.number,hs,hx,hw,hC,
    one_le_pow₀ hL,by linarith,?_,?_,?_,h.small,h.tube_bound⟩
  · exact (le_add_of_nonneg_right hb.le).trans (le_mul_of_one_le_left hb₀.le (one_le_pow₀ h.gain))
  · have hv := mul_le_mul hm.upper (le_add_of_nonneg_left hb') hb.le hz.le
    linarith only [mul_le_mul_of_nonneg_left hH hc.le,he,
      mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*(2+C)),mul_nonneg hz.le hb₀.le]
  · have hv := mul_le_mul hm.upper hn
      (mul_nonneg (Nat.cast_nonneg _) (beta_pos s).le) hz.le
    linarith only [mul_le_mul_of_nonneg_left hH hc.le,he,hn,hR,
      mul_le_mul_of_nonneg_left hv (sq_nonneg C),
      mul_nonneg (mul_pos hc hz).le hb₀.le]

end
end KPZ.Centered
