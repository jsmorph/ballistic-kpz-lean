module

public import KPZ.Fields.PanelCells

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {t : ℝ≥0} {C p ε u : ℝ} {a j : ℤ}

private theorem mean_index :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ j a : ℤ, a ∈ cell (cellSize t) j → |(a : ℝ)| ≤ t/2 →
      beta t * (1+|(j : ℝ)|) ≤ B t a + 3*beta t := by
  filter_upwards [eventually_gt_atTop 0,mean_linear (by norm_num : (1/2 : ℝ) < 1)]
    with t ht h j a ha hz
  have h₁ := cell_index_bound (cellSize_pos ht) ha (spatialWidth_pos ht) (Nat.le_ceil _)
  have h₂ := h a (by linarith)
  have hh : 1 + |(j : ℝ)| ≤ B t a / beta t + 3 := by linarith only [h₁,h₂]
  have hb := beta_pos t
  have he := mul_le_mul_of_nonneg_left hh hb.le
  rwa [mul_add (beta t) (_/_),mul_div_cancel₀ _ hb.ne',mul_comm (beta t) 3] at he

private theorem absorb_square {b X v A L : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hL : 0 < L) (hε : 0 < ε) (hε' : ε ≤ 1) (hu : 1 ≤ v)
    (h : b*A^2 ≤ X + L*b*v) :
    3*C*b*A / ε ≤ ε*X + (L+9*C^2)*b*v/ε^3 := by
  have hz : 0 < 9*C^2*b/ε^2 := by positivity
  have h₁ : (3*C*b*A/ε)^2 ≤ (X+L*b*v) * (9*C^2*b/ε^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h hz.le)
    exact le_of_eq (by ring)
  apply (young_bound h₁ hε hz).trans
  rw [mul_add ε,add_assoc]
  apply add_le_add le_rfl
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε' (n := 4))
    (show 0 ≤ L*v from mul_nonneg hL.le (zero_le_one.trans hu))
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 9*C^2 by positivity)
  field_simp
  linarith only [h₂,h₃]

theorem panel_error (hC : 0 < C) (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ j a : ℤ,
      a ∈ cell (cellSize t) j → |(a : ℝ)| ≤ t/2 → ∀ u ε : ℝ, 1 ≤ u → 0 < ε → ε ≤ 1 →
      3 * (C * beta t * (cellParameter u j)^p) / ε ≤
        ε*B t a + D * beta t * u^(2*p)/ε^3 := by
  obtain ⟨D,hD,h⟩ := log_power_absorb zero_lt_one
    (mul_pos (by norm_num : (0 : ℝ) < 2) hp) zero_lt_one
  refine ⟨3+D+9*C^2,by positivity,?_⟩
  filter_upwards [mean_index] with t h₀ j a ha hz u ε hu hε hε'
  have h₁ := h (1+|(j : ℝ)|) u (le_add_of_nonneg_right (abs_nonneg _)) hu
  have hu' := zero_lt_one.trans_le hu
  have h₂ := (hu'.trans_le (cellParameter_ge u j)).le
  unfold cellParameter at h₂
  rw [one_mul,one_mul,mul_comm (2 : ℝ) p,rpow_mul h₂,rpow_two,mul_comm p (2 : ℝ)] at h₁
  have hb := beta_pos t
  have h₃ := one_le_rpow hu (mul_pos (show (0 : ℝ) < 2 by norm_num) hp).le
  rw [← mul_assoc,← mul_assoc]
  apply absorb_square hb hC (by positivity) hε hε' h₃
  have hh := mul_le_mul_of_nonneg_left h₁ hb.le
  unfold cellParameter
  linarith only [hh,h₀ _ _ ha hz,mul_le_mul_of_nonneg_left h₃ hb.le]

end
end KPZ.Fields
