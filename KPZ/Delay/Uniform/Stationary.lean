module

public import KPZ.Delay.Uniform.Comparison

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

open KPZ.Brownian (varianceAt)

private theorem log_time (hB : 1 < B) (hn : 2 ≤ n) :
    (log (2+((n^B:ℝ≥0):ℝ)))^2 ≤ (1+B)^2 * (log (n:ℝ))^2 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hp := Real.rpow_pos_of_pos hn₀ B
  have hm : 2 ≤ (n:ℝ)^B := hn'.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ)) hB.le)
  rw [NNReal.coe_rpow,← mul_pow]
  apply pow_le_pow_left₀ (log_nonneg (by linarith))
  have hx : 2+(n:ℝ)^B ≤ (n:ℝ)*(n:ℝ)^B := by nlinarith
  apply (log_le_log (by positivity) hx).trans
  rw [log_mul hn₀.ne' hp.ne',log_rpow hn₀]
  exact le_of_eq (by ring)

private theorem loss (hC : 0 < C) (hA : 0 < A) :
    ∀ᶠ n : ℝ≥0 in atTop, (log (n:ℝ))^2 * (2*(C/(n:ℝ)^2)) ≤ A/2 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 2)).def
    (by positivity : 0 < A/(4*C))
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually h,
    eventually_gt_atTop 0] with n hn hn'
  have hp := NNReal.coe_pos.mpr hn'
  simp only [id_eq,rpow_two,norm_eq_abs,abs_of_nonneg (sq_nonneg (log (n:ℝ))),
    abs_of_nonneg (sq_nonneg (n:ℝ))] at hn
  apply (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*(C/(n:ℝ)^2))).trans
  exact le_of_eq (by field_simp; norm_num)

theorem at_width (hρ : StationarySlopes ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℝ≥0 in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ)+1 ≤ spatialWidth n →
      c ≤ (log (n:ℝ))^2 * (varianceAt ρ (m+1)-varianceAt ρ m) := by
  obtain ⟨B,C,hB,hC,hh⟩ := comparison hρ
  obtain ⟨c,K,hc,_,h⟩ := finite
  let A := c/(1+B)^2
  have hB₀ := zero_lt_one.trans hB
  have hA : 0 < A := by unfold A; positivity
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hu := (tendsto_rpow_atTop (sub_pos.mpr hB)).comp ht
  refine ⟨A/2,half_pos hA,?_⟩
  filter_upwards [hh,eventually_ge_atTop 2,ht.eventually_ge_atTop K,
    hu.eventually_ge_atTop K,loss hC hA] with n hh hn hn' hk he m hm hw
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn)
  have ht' : K*n ≤ ((n^B:ℝ≥0):ℝ) := by
    rw [NNReal.coe_rpow,← le_div_iff₀ hp,← rpow_sub_one hp.ne']
    exact hk
  have hw' := (le_add_of_nonneg_right zero_le_one).trans hw
  have h₀ := h n (n^B) hn' ht' m hm hw'
  have h₁ : A ≤ (log (n:ℝ))^2 * flatStep (n^B) (flatLevel 0) m := by
    unfold A
    rw [div_le_iff₀' (by positivity)]
    rw [← mul_assoc]
    exact h₀.trans (mul_le_mul_of_nonneg_right (log_time hB hn)
      (step_nonneg _ (by exact_mod_cast hm)))
  have h₂ := (abs_le.mp (hh m hw')).2
  have h₃ := (abs_le.mp (hh (m+1) (by simpa using hw))).1
  rw [Nat.cast_add,Nat.cast_one] at h₃
  have h₄ : flatStep (n^B) (flatLevel 0) m ≤ varianceAt ρ (m+1) - varianceAt ρ m +
      2*(C/(n:ℝ)^2) := by
    unfold flatStep
    linarith only [h₂,h₃]
  linarith only [he,h₁,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (log (n:ℝ)))]

theorem stationary (hρ : StationarySlopes ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      c ≤ (log (2+(m:ℝ)))^2 * (varianceAt ρ (m+1)-varianceAt ρ m) := by
  obtain ⟨σ,hσ,h⟩ := width_power beta_growth
  obtain ⟨c,hc,g⟩ := at_width hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and
    (tendsto_natCast_atTop_atTop (R := ℝ≥0) |>.eventually g))
  refine ⟨c/(2/σ)^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with m hm hM
  obtain ⟨n,hn,hw,hw'⟩ := Brownian.nearby_width (m := m+1) (by omega)
  obtain ⟨hs,hg⟩ := hN n (by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₀ := hg m hm (by simpa using hw)
  rw [NNReal.coe_natCast] at h₀
  have hh : 0 ≤ varianceAt ρ (m+1)-varianceAt ρ m :=
    nonneg_of_mul_nonneg_right (hc.le.trans h₀)
      (sq_pos_of_pos (log_pos (by exact_mod_cast (show 1 < n by omega))))
  have hl : (n:ℝ)^σ ≤ (2+(m:ℝ))^2 := hs.trans (hw'.trans (by push_cast; nlinarith))
  have hlog : log (n:ℝ) ≤ 2/σ * log (2+(m:ℝ)) := by
    have hz := log_le_log (rpow_pos_of_pos (zero_lt_one.trans_le hn') σ) hl
    rw [log_rpow (by linarith),log_pow] at hz
    rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
    push_cast at hz
    linarith
  rw [div_le_iff₀' (by positivity),← mul_assoc,← mul_pow]
  exact h₀.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (log_nonneg hn') hlog 2) hh)

end
end KPZ.Delay.Uniform
