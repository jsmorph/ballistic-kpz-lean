module

public import KPZ.Fields.TileProbability

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {t : ℝ≥0} {C p ε u : ℝ} {x y j : ℤ}

private theorem log_power_small (hC : 0 < C) (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, C * (4 * log r)^p ≤ ε * r := by
  let k := (ε/C)^(1/p)
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [(isLittleO_log_rpow_atTop (show 0 < 1/p by positivity)).def
    (show 0 < k/4 by positivity),eventually_ge_atTop 1] with r hr hr'
  have hr₀ := zero_lt_one.trans_le hr'
  have hl := log_nonneg hr'
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg hl,abs_of_pos (rpow_pos_of_pos hr₀ _)] at hr
  have h : 4*log r ≤ k * r^(1/p) := by linarith
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h hp.le) hC.le).trans
  unfold k
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul (div_pos hε hC).le,
    ← rpow_mul hr₀.le,div_mul_cancel₀ _ hp.ne',rpow_one,rpow_one,
    ← mul_assoc,mul_div_cancel₀ _ hC.ne']

theorem log_power_absorb (hC : 0 < C) (hp : 0 < p) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ r u : ℝ, 1 ≤ r → 1 ≤ u →
      C * (u + 2*log r)^p ≤ ε * r + D * u^p := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((log_power_small hC hp hε).and (eventually_ge_atTop 1))
  have hl := log_nonneg (hR R le_rfl).2
  let K := 2 + 2*log R
  have hK : 0 < K := by unfold K; positivity
  refine ⟨C*K^p,by positivity,?_⟩
  intro r u hr hu
  have hr' := zero_lt_one.trans_le hr
  have hu' := zero_lt_one.trans_le hu
  have hs := log_nonneg hr
  by_cases h : u+2*log r ≤ K*u
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc C,← mul_rpow hK.le hu'.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h hp.le) hC.le
  have ht := le_mul_of_one_le_right hK.le hu
  have h₁ : R ≤ r := by
    by_contra! hlt
    have hlog := log_le_log hr' hlt.le
    have he := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl) hu
    unfold K at h
    linarith
  have h₂ : u+2*log r ≤ 4*log r := by
    have he : 2*u ≤ K*u := mul_le_mul_of_nonneg_right (by unfold K; linarith) hu'.le
    linarith
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₂ hp.le) hC.le).trans
    (hR r h₁).1

theorem shape_distance (ht : 0 < t) (hz : |((y : ℝ)-x)/t| ≤ 1) :
    |(y : ℝ)-x| / spatialWidth t ≤ 1 + shapeCost t x y / beta t := by
  rcases le_or_gt (|(y : ℝ)-x| / spatialWidth t) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right
      (div_nonneg (shapeCost_nonneg hz) (beta_pos t).le))
  apply le_add_of_nonneg_of_le zero_le_one
  rw [le_div_iff₀ (beta_pos t)]
  apply cost_lower ht hz h
  have hp := NNReal.coe_pos.mpr ht
  rw [div_mul_cancel₀ _ (spatialWidth_pos ht).ne',abs_div,abs_of_pos hp,
    div_mul_cancel₀ _ hp.ne']

theorem shape_index (ht : 0 < t) (hx : x ∈ cell (cellSize t) 0)
    (hy : y ∈ cell (cellSize t) j) (hz : |((y : ℝ)-x)/t| ≤ 1) :
    1 + |(j : ℝ)| ≤ 4 + shapeCost t x y / beta t := by
  have hw := spatialWidth_pos ht
  have hi := cell_index_bound (cellSize_pos ht) hy hw (Nat.le_ceil _)
  have hx' : |(x : ℝ)| / spatialWidth t ≤ 1 := by
    rw [div_le_one hw,abs_of_nonneg (cellSize_mem hx).1]
    exact (cellSize_mem hx).2.le
  have he := div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub (y : ℝ) x) hw.le
  rw [sub_div] at he
  linarith only [hi,hx',he,shape_distance ht hz]

theorem tile_absorb (hC : 0 < C) (hp : 0 < p) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {t : ℝ≥0} {x y j : ℤ} {u : ℝ}, 0 < t → 1 ≤ u →
      x ∈ cell (cellSize t) 0 → y ∈ cell (cellSize t) j → |((y : ℝ)-x)/t| ≤ 1 →
      C * beta t * (cellParameter u j)^p ≤ ε * shapeCost t x y + D * beta t * u^p := by
  obtain ⟨D,hD,h⟩ := log_power_absorb hC hp hε
  refine ⟨4*ε+D,by positivity,?_⟩
  intro t x y j u ht hu hx hy hz
  have hb := beta_pos t
  have hi := shape_index ht hx hy hz
  have he := (h _ _ (le_add_of_nonneg_right (abs_nonneg (j : ℝ))) hu).trans
    (add_le_add (mul_le_mul_of_nonneg_left hi hε.le) le_rfl)
  have hs := mul_le_mul_of_nonneg_right he hb.le
  rw [add_mul,mul_assoc ε,add_mul,div_mul_cancel₀ _ hb.ne'] at hs
  have hh := mul_le_mul_of_nonneg_left (one_le_rpow hu hp.le)
    (show 0 ≤ ε*beta t by positivity)
  unfold cellParameter
  linarith only [hs,hh]

end
end KPZ.Fields
