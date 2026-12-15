module

public import KPZ.Delay.Stationary
public import KPZ.Brownian.Positive

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Real Calibration Fields Equilibrium Brownian

variable {ρ : ProbabilityMeasure Profile}

theorem variance_lower (hρ : StationarySlopes ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, c*m ≤ (log m)^2 * varianceAt ρ m := by
  obtain ⟨σ,hσ,h⟩ := width_power beta_growth
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (stationary hρ))
  have hC := constant_pos
  refine ⟨(16*constant*(2/σ)^2)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with m h₁ hm
  obtain ⟨n,hn,hmn,hnm⟩ := nearby_width (m := m) (by omega)
  obtain ⟨hg,hs⟩ := hN n (h₁.trans hn)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hm.trans hn
  have hx : (n:ℝ)^σ ≤ (m:ℝ)^2 := hg.trans (hnm.trans (by nlinarith))
  have hlog : log n ≤ 2/σ * log m := by
    have hl := log_le_log (by positivity) hx
    rw [log_rpow (by linarith),log_pow] at hl
    rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
    push_cast at hl
    linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  apply (hs m hm hmn hnm).trans
  calc
    _ ≤ 16*constant * (2/σ * log m)^2 * varianceAt ρ m := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_nonneg (by linarith)) hlog _) (by positivity)) (Brownian.nonneg _ _)
    _ = _ := by ring

theorem lower_growth (hρ : StationarySlopes ρ) : LowerGrowth ρ := by
  obtain ⟨c,hc,h⟩ := variance_lower hρ
  intro δ K hδ hK
  have he := (isLittleO_log_rpow_rpow_atTop 2 hδ).def (by positivity : 0 < c/(2*K))
  obtain ⟨m,hm,hm',he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.and (tendsto_natCast_atTop_atTop.eventually he))).exists
  refine ⟨m,hm,?_⟩
  have hp : (0:ℝ) < m := by positivity
  simp only [rpow_two,norm_eq_abs,abs_of_nonneg (sq_nonneg (log m)),
    abs_of_pos (rpow_pos_of_pos hp δ)] at he
  by_contra! hg
  have h₁ := hm'.trans (mul_le_mul he hg (Brownian.nonneg ρ m) (by positivity))
  have h₂ : c/(2*K)*(m:ℝ)^δ * (K*m*(m:ℝ)^(-δ)) = c*m/2 := by
    rw [rpow_neg hp.le]
    field_simp
  rw [h₂] at h₁
  linarith only [h₁,mul_pos hc hp]

theorem width_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop, c * spatialWidth t ≤ beta t^2 * (log (2+(t:ℝ)))^2 := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨c,hc,h⟩ := variance_lower hρ
  obtain ⟨B,hB,hb⟩ := second_window hρ
  have ht := spatialWidth_tendsto beta_growth
  refine ⟨c/(2*B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 2,
    (tendsto_nat_floor_atTop.comp ht).eventually h] with t h₁ h₂ h
  let m := ⌊spatialWidth t⌋₊
  change c*m ≤ (log m)^2 * varianceAt ρ m at h
  have hm : 1 ≤ (m:ℝ) := by
    have : 1 ≤ m := Nat.le_floor (by push_cast;linarith)
    exact_mod_cast this
  have hm' : (m:ℝ) ≤ spatialWidth t := Nat.floor_le (by linarith)
  have hw : spatialWidth t ≤ 2*m := by
    linarith [show spatialWidth t < (m:ℝ)+1 from Nat.lt_floor_add_one _]
  have hl : log m ≤ log (2+(t:ℝ)) := log_le_log (by linarith)
    (hm'.trans ((spatialWidth_le t).trans (le_add_of_nonneg_left (by norm_num))))
  have he := h.trans (mul_le_mul (pow_le_pow_left₀ (log_nonneg hm) hl _)
    (hb t h₁ m hm') (Brownian.nonneg ρ m) (sq_nonneg _))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hw hc.le]

end
end KPZ.Delay
