module

public import KPZ.SharpMean.Decay

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

private theorem iterate (hD : 0 < D) (hA : 0 < A) (hr : r < 1)
    (h₁ : ∀ j : ℕ, 2*B (time t j) (site x j) ≤
      B (time t (j+1)) (site x (j+1)) + D*error (time t j) (site x j) ξ)
    (h₂ : ∀ j : ℕ, error (time t j) (site x j) ξ ≤
      (2:ℝ)^j*A*r^j*error t x ξ) (j : ℕ) :
    (2:ℝ)^j*B t x ≤ B (time t j) (site x j) +
      (2:ℝ)^j*(D*A/(2*(1-r)))*(1-r^j)*error t x ξ := by
  induction j with
  | zero => simp [time,site]
  | succ j ih =>
    have he : (2:ℝ)^(j+1)*(D*A/(2*(1-r)))*(1-r^(j+1))*error t x ξ =
        2*((2:ℝ)^j*(D*A/(2*(1-r)))*(1-r^j)*error t x ξ) +
          D*((2:ℝ)^j*A*r^j*error t x ξ) := by
      have h := sub_pos.mpr hr
      rw [pow_succ,pow_succ]
      field_simp
      ring
    rw [he,pow_succ]
    linarith only [ih,h₁ j,mul_le_mul_of_nonneg_left (h₂ j) hD.le]

private theorem comparison (ht : 0 < t) (ha : a < 1) (hx : |(x:ℝ)| ≤ a*t)
    (h : ∀ j : ℕ, (2:ℝ)^j*B t x ≤ B (time t j) (site x j) + (2:ℝ)^j*C) :
    B t x ≤ shapeCost t 0 x + C := by
  by_contra! hh
  have ht' := NNReal.coe_pos.mpr ht
  let ε := (B t x - (shapeCost t 0 x + C))/(2*t)
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have h₀ : Tendsto (time t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0) < 2)).atTop_mul_const ht
  obtain ⟨j,hj⟩ := (h₀.eventually (mean_shape_upper ha he)).exists
  have h₁ := (h j).trans (add_le_add (hj (site x j) (inside hx j)) le_rfl)
  rw [time,site,shape_scaled,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,
    mul_left_comm ε,← mul_add,← mul_add] at h₁
  have h₂ := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^j)).mp h₁
  have h₃ : ε*(2*t) = B t x - (shapeCost t 0 x + C) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [h₂,h₃,hh]

theorem small_angle (hξ : 0 < ξ) (hx : ξ < ξ') (hx' : ξ' < 1/2) (h : Concentrates ξ) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |(x:ℝ)| ≤ a*t → B t x ≤ shapeCost t 0 x + C*error t x ξ' := by
  obtain ⟨a,D,ha,ha',hD,hd⟩ := double hξ hx hx' h
  obtain ⟨A,r,hA,hr,hr',hg⟩ := decay (hξ.trans hx) hx'
  obtain ⟨T,hT⟩ := eventually_atTop.mp hd
  let C := D*A/(2*(1-r))
  have hC : 0 < C := div_pos (by positivity) (mul_pos zero_lt_two (sub_pos.mpr hr'))
  refine ⟨a,C,ha,ha',hC,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 1] with t ht ht' x h₀
  have ht₀ := zero_lt_one.trans_le ht'
  have hs := shape_nn ht₀ (x := 0) (y := x) (by
    rw [Int.cast_zero,sub_zero]
    exact h₀.trans (mul_le_of_le_one_left t.coe_nonneg (by linarith)))
  have h₁ := hg t ht' x hs
  apply comparison ht₀ (by linarith : a < 1) h₀
  intro j
  refine (iterate hD hA hr' ?_ h₁ j).trans ?_
  · intro i
    rw [time_succ,site_succ]
    exact hT _ (ht.trans (time_ge _ _)) _ (inside h₀ _)
  apply add_le_add le_rfl
  have he : 0 ≤ error t x ξ' := mul_nonneg (beta_pos _).le
    (rpow_nonneg (zero_le_one.trans (size_one hs)) _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (show 0 ≤ (2:ℝ)^j*C by positivity) (sub_le_self _ (pow_nonneg hr.le _))) he

end
end KPZ.SharpMean
