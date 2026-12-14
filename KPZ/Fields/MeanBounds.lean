module

public import KPZ.Fields.MeanOrder
public import KPZ.Fields.Modulus

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {t : ℝ≥0} {x : ℤ} {A E p : ℝ}

theorem seed_cost_mgf (ht : 0 < t) :
    (∫ ω, exp (1/beta t * ((seed 0 ω : ℝ) - speed*t)) ∂clocks t) ≤ exp 1 := by
  apply (centeredMGF_le (one_div_pos.mpr (beta_pos t)).le ht).trans
  apply exp_monotone
  rw [mul_comm]
  exact normalizedPressure_le ht

theorem mean_from_lower (ht : 0 < t) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : (clocks t).real {ω | Q0 t 0 x ω < A-E} ≤ p) :
    (1-p)*A - E - beta t * exp 1 ≤ B t x := by
  let F := {ω | Q0 t 0 x ω < A-E}
  let Z (ω : Slice) := exp (1/beta t * ((seed 0 ω : ℝ) - speed*t))
  have hb := beta_pos t
  have hm : MeasurableSet F := measurableSet_lt (measurable_Q0 _ _ _) measurable_const
  have hi : Integrable Z (clocks t) := seed_centered_integrable (one_div_pos.mpr hb).le _
  have hf : (∫ ω, A-E - F.indicator (fun _ => A) ω - beta t * Z ω ∂clocks t) ≤ B t x := by
    apply integral_mono_ae (((integrable_const _).sub
      ((integrable_const _).indicator hm)).sub (hi.const_mul _)) (Q0_integrable _ _ _)
    filter_upwards [finite_depth t] with ω hd
    simp only [Pi.sub_apply]
    by_cases hw : ω ∈ F
    · rw [Set.indicator_of_mem hw]
      have hz : (seed 0 ω : ℝ) - speed*t ≤ beta t * Z ω := by
        rw [← div_le_iff₀' hb]
        unfold Z
        rw [one_div,← div_eq_inv_mul]
        linarith [add_one_le_exp (((seed 0 ω : ℝ) - speed*t) / beta t)]
      unfold Q0
      linarith only [score0_le_seed (hd 0) x,hE,hz]
    · rw [Set.indicator_of_notMem hw,sub_zero]
      exact (sub_le_self _ (mul_pos hb (exp_pos _)).le).trans (le_of_not_gt hw)
  have hF : (clocks t).real F ≤ p := h
  have hZ : (∫ ω, Z ω ∂clocks t) ≤ exp 1 := seed_cost_mgf ht
  rw [integral_sub (f := fun ω => A-E - F.indicator (fun _ => A) ω)
    ((integrable_const _).sub ((integrable_const _).indicator hm)) (hi.const_mul _),
    integral_sub (integrable_const _) ((integrable_const _).indicator hm),
    integral_indicator_const _ hm,integral_const,probReal_univ,one_smul,
    smul_eq_mul,integral_const_mul] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left hZ hb.le,mul_le_mul_of_nonneg_right hF hA]

theorem mean_from_upper (hA : 0 ≤ A)
    (h : (clocks t).real {ω | A < Q0 t 0 x ω} ≤ p) :
    B t x ≤ A + speed*t*p := by
  let F := {ω | A < Q0 t 0 x ω}
  have hm : MeasurableSet F := measurableSet_lt measurable_const (measurable_Q0 _ _ _)
  have hi : B t x ≤ ∫ ω, A + F.indicator (fun _ => speed*t) ω ∂clocks t := by
    apply integral_mono (Q0_integrable _ _ _)
      ((integrable_const _).add ((integrable_const _).indicator hm))
    intro ω
    simp only [Pi.add_apply]
    by_cases hw : ω ∈ F
    · rw [Set.indicator_of_mem hw]
      exact (sub_le_self _ (score0_nonneg _ _ _)).trans (le_add_of_nonneg_left hA)
    · rw [Set.indicator_of_notMem hw,add_zero]
      exact le_of_not_gt hw
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
    integral_indicator_const _ hm,integral_const,probReal_univ,one_smul,smul_eq_mul] at hi
  rw [mul_comm (speed*(t : ℝ))]
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (mul_nonneg speed_pos.le t.coe_nonneg)))

theorem mean_shape_upper {q ε : ℝ} (hq : q < 1) (hε : 0 < ε) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x : ℝ)| ≤ q*t →
      B t x ≤ shapeCost t 0 x + ε*t := by
  let C := scoreFactor q 1 + 2
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [ht.eventually (shapeError_eventually C (half_pos hε)),
    ht.eventually_ge_atTop (6*speed/(ε/2)),eventually_gt_atTop 0,
    interior_eventually hq zero_lt_one] with t he ht' ht₀ h x hx
  have hp := NNReal.coe_pos.mpr ht₀
  have hz : |((x : ℝ)-↑(0 : ℤ))/t| ≤ 1 := by
    rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hx.trans (mul_le_mul_of_nonneg_right hq.le hp.le)
  have hC : 0 < C := add_pos (scoreFactor_pos hq zero_lt_one) (by norm_num)
  have hh : B t x ≤ shapeCost t 0 x + C * shapeError t + speed*t*(6*(t : ℝ)^(-(1:ℝ))) := by
    apply mean_from_upper (add_nonneg (mul_nonneg t.coe_nonneg (loss_nonneg hz)) (mul_nonneg hC.le (sqrt_nonneg _)))
    apply le_trans _ h
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    refine ⟨x,hx,?_⟩
    rintro ⟨k,hk,hd⟩
    apply (show shapeCost t 0 x + C*shapeError t < Q0 t 0 x ω from hw).not_ge
    rw [Q0,score0_eq hk,shapeCost,Int.cast_zero,sub_zero,loss]
    rw [scoreShape] at hd
    unfold C
    linarith [(abs_le.mp hd).1]
  have hf : speed*(t : ℝ)*(6*(t : ℝ)^(-(1:ℝ))) = 6*speed := by
    rw [rpow_neg hp.le,rpow_one]
    field_simp
  rw [hf] at hh
  change C * shapeError t ≤ ε/2*t at he
  have h₀ : 6*speed ≤ t*(ε/2) := (div_le_iff₀ (half_pos hε)).mp ht'
  linarith only [he,h₀,hh]

theorem loss_linear {z : ℝ} (hz : |z| ≤ 1) : loss z ≤ speed * |z| := by
  rw [← loss_abs]
  rcases (abs_nonneg z).eq_or_lt with h|h
  · rw [← h,loss_zero,mul_zero]
  have he := loss_secant h hz le_rfl
  rw [div_one,div_le_iff₀ h] at he
  exact he.trans (mul_le_mul_of_nonneg_right (loss_upper (by norm_num)) h.le)

theorem mean_small {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/4 ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |(x : ℝ)| ≤ ρ*t → B t x ≤ c*t := by
  let ρ := min (1/4) (c/2/speed)
  have hv := speed_pos
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ' : ρ ≤ 1/4 := min_le_left _ _
  refine ⟨ρ,hρ,hρ',?_⟩
  filter_upwards [mean_shape_upper (show ρ < 1 by linarith) (half_pos hc),eventually_gt_atTop 0]
    with t h ht x hx
  have hp := NNReal.coe_pos.mpr ht
  have hz : |((x : ℝ)-↑(0 : ℤ))/t| ≤ ρ := by
    rwa [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hh := (loss_linear (hz.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left hz hv.le)
  have hl : ρ*speed ≤ c/2 := (le_div_iff₀ hv).mp (min_le_right _ _)
  apply (h x hx).trans
  unfold shapeCost
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_left hl hp.le]

end
end KPZ.Fields
