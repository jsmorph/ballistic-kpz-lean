module

public import KPZ.SharpMean.Large

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

private theorem combined (hq : q < 1) (hξ : 1/4 < ξ) (hξ' : ξ < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
      |B t x - shapeCost t 0 x| ≤ C*error t x ξ := by
  obtain ⟨η,hη,hη'⟩ := exists_between hξ
  obtain ⟨a,A,ha,_,hA,hs⟩ := small_angle (by linarith : 0 < η) hη' hξ'
    (EnvelopeMarks.strong_tail hη (hη'.trans hξ'))
  obtain ⟨D,hD,hd⟩ := larger_angles ha hq hξ hξ'
  let C := max 1 (max A D)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,hd,Fields.mean_lower hq,eventually_gt_atTop 0]
    with t hs hd hm ht x hx
  have h₀ := shape_nn ht (x := 0) (y := x)
    (by rw [Int.cast_zero,sub_zero]; exact hx.trans (mul_le_of_le_one_left t.coe_nonneg hq.le))
  have h₁ : 1 ≤ error t x ξ := one_le_mul_of_one_le_of_one_le (beta_one_le _)
    (one_le_rpow (size_one h₀) (by linarith))
  have h₂ := one_le_mul_of_one_le_of_one_le hC h₁
  rw [abs_le]
  constructor
  · have hl := hm x hx
    have hw := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) t.coe_nonneg)
    rw [shapeCost,Int.cast_zero,sub_zero]
    linarith only [hl,hw,h₂]
  rw [sub_le_iff_le_add']
  rcases le_or_gt |(x:ℝ)| (a*t) with h|h
  · exact (hs x h).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (zero_le_one.trans h₁)))
  exact (hd x hx h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (zero_le_one.trans h₁)))

theorem uniform (hq : q < 1) (hξ : 1/4 < ξ) (hξ' : ξ < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
      |B t x - shapeCost t 0 x| ≤ C*error t x ξ := by
  obtain ⟨C,hC,h⟩ := combined hq hξ hξ'
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let D := max C (speed*T)
  have hD : C ≤ D := le_max_left _ _
  refine ⟨D,hC.trans hD,fun t ht x hx => ?_⟩
  have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
  have hv : |((x:ℝ)-↑(0:ℤ))/t| ≤ 1 := by
    rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos ht',div_le_iff₀ ht']
    exact hx.trans (mul_le_mul_of_nonneg_right hq.le ht'.le)
  have hs := shapeCost_nonneg hv
  have h₁ : 1 ≤ error t x ξ := one_le_mul_of_one_le_of_one_le (beta_one_le _)
    (one_le_rpow (size_one hs) (by linarith))
  rcases le_total T t with h|h
  · exact (hT t h x hx).trans (mul_le_mul_of_nonneg_right hD (zero_le_one.trans h₁))
  have he : speed*t ≤ D*error t x ξ := (mul_le_mul_of_nonneg_left
    (show (t:ℝ) ≤ T from h) speed_pos.le).trans ((show speed*T ≤ D from le_max_right _ _).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hC.trans hD)) h₁))
  have hu : shapeCost t 0 x ≤ t*speed :=
    mul_le_mul_of_nonneg_left (loss_upper hv) t.coe_nonneg
  rw [abs_le]
  constructor <;> linarith only [he,hu,hs,B_nonneg t x,B_upper t x]

end
end KPZ.SharpMean
