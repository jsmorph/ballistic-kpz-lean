module

public import KPZ.SharpMean.Profile

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

theorem central (hK : 1 ≤ K) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |(x:ℝ)| ≤ a*t → K*size t x*beta t < c*t := by
  let a := min (1/2) (c/(2*K*speed))
  have hs := speed_pos
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := min_le_left _ _
  have hu : a*(2*K*speed) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [beta_div_tendsto.eventually_lt_const (by positivity : 0 < c/(2*K)),
    eventually_gt_atTop 0] with t hb ht x hx
  have ht' := NNReal.coe_pos.mpr ht
  have h₁ : |(x:ℝ)/t| ≤ a := by rwa [abs_div,abs_of_pos ht',div_le_iff₀ ht']
  have h₂ := (loss_linear (h₁.trans (by linarith))).trans (mul_le_mul_of_nonneg_left h₁ hs.le)
  have h₃ := (div_lt_div_iff₀ ht' (by positivity : 0 < 2*K)).mp hb
  rw [mul_assoc,size_mul,shapeCost,Int.cast_zero,sub_zero]
  linarith only [h₃,mul_le_mul_of_nonneg_right hu ht'.le,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K*t by positivity)]

variable {L : ℝ} {η₁ ν : Slice}

theorem Panels.midpoint (h : Panels t x K ω η₁ ν) (hK : 1 ≤ K) (ht : K ≤ t)
    (hx : |(x:ℝ)| ≤ t/2) (hu : Fits t (allowance K) L c)
    (hu' : Fits (t+t) (allowance K) L c) (hd : allowance K*size t x*beta t < c*t) :
    Within (t+t) (2*x) (L*size t x) ∧
    ∃ z : ℤ, Within t z (L*size t x) ∧ Within t (2*x-z) (L*size t x) ∧
      Q0 (t+t) 0 (2*x) ν = Q0 t 0 z ω + Q0 t z (2*x) η₁ := by
  have ht' : 0 < (t:ℝ) := zero_lt_one.trans_le (hK.trans ht)
  have hp := NNReal.coe_pos.mp ht'
  have hs := shape_nn hp (x := 0) (y := x) (by rw [Int.cast_zero,sub_zero]; linarith)
  have h₁ := size_one hs
  obtain ⟨z,hz,hi,ho⟩ := h.split hK ht hx
  refine ⟨?_,z,hu _ h₁ hd _ hi,hu _ h₁ hd _ ho,hz⟩
  have h₀ : 2 ≤ allowance K := by unfold allowance; linarith
  have h₂ := mul_le_mul_of_nonneg_left
    (beta_twice hp (add_pos hp hp) (by rw [two_mul]))
    (show 0 ≤ allowance K*size t x by positivity)
  apply hu' _ h₁ (by rw [NNReal.coe_add]; linarith only [h₂,hd])
  have hv : |((2*x:ℤ):ℝ)/((t+t:ℝ≥0):ℝ)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (NNReal.coe_pos.mpr (add_pos hp hp)),div_le_iff₀
      (NNReal.coe_pos.mpr (add_pos hp hp)),doubled,NNReal.coe_add]
    linarith
  rw [bill_inside hv]
  have hs' := shape_twice t x
  simp only [shapeCost,Int.cast_zero,sub_zero] at hs' hs
  apply le_trans _ (mul_le_mul_of_nonneg_left (beta_mono hp
    (show t ≤ t+t by simp)) (show 0 ≤ allowance K*size t x by positivity))
  rw [mul_assoc,size_mul,hs',shapeCost,Int.cast_zero,sub_zero]
  linarith only [mul_le_mul_of_nonneg_right h₀ (add_nonneg (beta_pos t).le hs),beta_pos t]

end
end KPZ.SharpMean
