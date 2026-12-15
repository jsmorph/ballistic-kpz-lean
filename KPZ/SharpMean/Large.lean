module

public import KPZ.SharpMean.Telescope
public import KPZ.EnvelopeMarks.Tail

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

private theorem rough {θ : ℝ} (hq : q < 1) (hθ : 1/2 < θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
      B t x ≤ shapeCost t 0 x + A*(t:ℝ)^θ := by
  let C := scoreFactor q 1 + 2
  have hC : 0 < C := add_pos (scoreFactor_pos hq zero_lt_one) zero_lt_two
  have hs := speed_pos
  refine ⟨C+6*speed,by positivity,?_⟩
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
      (shape_error_power hθ zero_lt_one),eventually_ge_atTop 1,
      interior_eventually hq zero_lt_one] with t he ht h x hx
  have ht' : 1 ≤ (t:ℝ) := ht
  have hp := zero_lt_one.trans_le ht'
  have hn := shape_nn (zero_lt_one.trans_le ht) (x := 0) (y := x) (by
    rw [Int.cast_zero,sub_zero]
    exact hx.trans (mul_le_of_le_one_left hp.le hq.le))
  have hh : B t x ≤ shapeCost t 0 x + C*shapeError t + speed*t*(6*(t:ℝ)^(-(1:ℝ))) := by
    apply mean_from_upper (add_nonneg hn (mul_nonneg hC.le (sqrt_nonneg _)))
    apply le_trans _ h
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    refine ⟨x,hx,?_⟩
    rintro ⟨k,hk,hd⟩
    apply (show shapeCost t 0 x + C*shapeError t < Q0 t 0 x ω from hw).not_ge
    rw [Q0,score0_eq hk,shapeCost,Int.cast_zero,sub_zero,loss]
    rw [scoreShape] at hd
    unfold C
    linarith only [(abs_le.mp hd).1]
  have hf : speed*(t:ℝ)*(6*(t:ℝ)^(-(1:ℝ))) = 6*speed := by
    rw [rpow_neg hp.le,rpow_one]
    field_simp
  rw [hf] at hh
  simp only [id_eq,one_mul] at he
  linarith only [hh,mul_le_mul_of_nonneg_left he hC.le,
    le_mul_of_one_le_right hs.le (one_le_rpow ht' (by linarith : 0 ≤ θ))]

theorem factored (hs : 0 ≤ shapeCost t 0 x) (ξ : ℝ) :
    error t x ξ = beta t^(1-ξ) * (beta t+shapeCost t 0 x)^ξ := by
  rw [← size_mul,mul_rpow (zero_le_one.trans (size_one hs)) (beta_pos _).le,
    mul_comm (size t x ^ ξ),← mul_assoc,← rpow_add (beta_pos _),sub_add_cancel,rpow_one,error]

private theorem power (ha : 0 < a) (hq : q < 1) (hξ : 0 < ξ) (hξ' : ξ < 1/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
      a*t < |(x:ℝ)| → (t:ℝ)^((1-ξ)/3+ξ) ≤ A*error t x ξ := by
  obtain ⟨C,hC,h⟩ := EnvelopeMarks.cube_bounds
  let L := loss (min a (1/2))
  have hL : 0 < L := Range.estimates.window.loss_pos (lt_min ha (by norm_num))
    ((min_le_right _ _).trans (by norm_num))
  refine ⟨C^(1-ξ)*(L⁻¹)^ξ,by positivity,fun t ht x hx ha' => ?_⟩
  have ht₀ := zero_lt_one.trans_le ht
  have ht' := NNReal.coe_pos.mpr ht₀
  have hv : min a (1/2) ≤ |(x:ℝ)/t| := by
    rw [abs_div,abs_of_pos ht',le_div_iff₀ ht']
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht'.le).trans ha'.le
  have hv' : |(x:ℝ)/t| ≤ 1 := by
    rw [abs_div,abs_of_pos ht',div_le_iff₀ ht']
    exact hx.trans (mul_le_mul_of_nonneg_right hq.le ht'.le)
  have hs : L*(t:ℝ) ≤ shapeCost t 0 x := by
    rw [shapeCost,Int.cast_zero,sub_zero,mul_comm]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    rw [← loss_abs]
    exact loss_mono ⟨le_min ha.le (by norm_num),(min_le_right _ _).trans (by norm_num)⟩
      ⟨abs_nonneg _,hv'⟩ hv
  have h₁ : (t:ℝ) ≤ L⁻¹*(beta t+shapeCost t 0 x) := by
    rw [inv_mul_eq_div,le_div_iff₀ hL]
    linarith only [hs,beta_pos t]
  have h₀ := (mul_pos hL ht').le.trans hs
  rw [factored h₀,rpow_add ht',show (1-ξ)/3 = 1/3*(1-ξ) by ring,
    rpow_mul ht'.le,mul_mul_mul_comm]
  rw [← mul_rpow (zero_le_one.trans hC) (beta_pos _).le,← mul_rpow (inv_nonneg.mpr hL.le)
    (add_nonneg (beta_pos t).le h₀)]
  exact mul_le_mul (rpow_le_rpow (by positivity) (h _ ht).1 (by linarith))
    (rpow_le_rpow ht'.le h₁ hξ.le) (by positivity) (by have := beta_pos t; positivity)

theorem larger_angles (ha : 0 < a) (hq : q < 1) (hξ : 1/4 < ξ) (hξ' : ξ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
      a*t < |(x:ℝ)| → B t x ≤ shapeCost t 0 x + C*error t x ξ := by
  obtain ⟨A,hA,h⟩ := rough hq (by linarith : 1/2 < (1-ξ)/3+ξ)
  obtain ⟨K,hK,h'⟩ := power ha hq (by linarith) hξ'
  refine ⟨A*K,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t h ht x hx hx'
  rw [mul_assoc]
  exact (h x hx).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h' _ ht _ hx hx') hA.le))

end
end KPZ.SharpMean
