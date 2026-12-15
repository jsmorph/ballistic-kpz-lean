module

public import KPZ.SharpMean.Outcome

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {L : ℝ} {η₁ ν : Slice}

private theorem step (h : Outcome t x K (L*size t x) H ξ ω η₁ ν) (hK : 1 ≤ K)
    (hL : 1 ≤ L) (hH : 0 < H) (ht : K ≤ t) (hx : |(x:ℝ)| ≤ t/2)
    (hx' : 0 ≤ x) (hξ : 0 < ξ)
    (hu : Fits t (allowance K) L c) (hu' : Fits (t+t) (allowance K) L c)
    (hd : allowance K*size t x*beta t < c*t)
    (hm : ∀ x a b : ℤ, 2*|x| ≤ a+b → |(a:ℝ)| ≤ t/2 → |(b:ℝ)| ≤ t/2 →
      2*B t x ≤ B t a + B t b + 2) :
    2*B t x ≤ B (t+t) (2*x) + (2+4*H*L^ξ)*error t x ξ := by
  have ht' : 0 < (t:ℝ) := zero_lt_one.trans_le (hK.trans ht)
  have hp := NNReal.coe_pos.mp ht'
  have hs := shape_nn hp (x := 0) (y := x) (by rw [Int.cast_zero,sub_zero]; linarith)
  have h₀ := size_one hs
  obtain ⟨hw,z,h₁,h₂,h₃⟩ := h.toPanels.midpoint hK ht hx hu hu' hd
  have h₄ := h.errors hw h₁ h₂ h₃
  have h₅ := hm x z (2*x-z) (by rw [abs_of_nonneg hx']; omega) h₁.speed h₂.speed
  have h₆ := mul_le_mul_of_nonneg_left (beta_twice hp (add_pos hp hp) (by rw [two_mul]))
    (show 0 ≤ H*(L*size t x)^ξ by positivity)
  have h₇ := one_le_mul_of_one_le_of_one_le (beta_one_le t) (one_le_rpow h₀ hξ.le)
  rw [mul_rpow (zero_le_one.trans hL) (zero_le_one.trans h₀)] at h₄ h₆
  unfold error
  linarith only [h₄,h₅,h₆,h₇]

theorem double (hξ : 0 < ξ) (hx : ξ < ξ') (hx' : ξ' < 1/2) (h : Concentrates ξ) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 0 < A ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |(x:ℝ)| ≤ a*t → 2*B t x ≤ B (t+t) (2*x) + A*error t x ξ' := by
  obtain ⟨K,hK,h₀⟩ := anchors
  have hK' : 1 ≤ allowance K := by unfold allowance; linarith
  obtain ⟨L,c,hL,hc,hu⟩ := fits hK'
  obtain ⟨a,ha,ha',hd⟩ := central hK' hc
  obtain ⟨H,hH,h₁⟩ := close hξ hx hx' h
    (show 0 < L*(1+speed) by have := speed_pos; positivity)
  refine ⟨a,2+4*H*L^ξ',ha,ha',by positivity,?_⟩
  filter_upwards [hu,later hu,hd,h₁,later h₁,mean_pair,
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually_ge_atTop K]
    with t hu hu' hd he he' hm ht x hx₀
  have ht₁ : 1 ≤ t := hK.trans ht
  have ht₂ : 1 ≤ t+t := ht₁.trans (le_add_of_nonneg_right zero_le)
  have ht₀ := zero_lt_one.trans_le ht₁
  have hx₁ : |((|x|:ℤ):ℝ)| ≤ a*t := by simpa using hx₀
  have hx₂ : |((|x|:ℤ):ℝ)| ≤ t/2 := by
    linarith only [hx₁,mul_le_mul_of_nonneg_right ha' t.coe_nonneg]
  have hx₃ : |((|x|:ℤ):ℝ)| ≤ t := by linarith only [hx₂,t.coe_nonneg]
  have h₂ := size_one (shape_nn ht₀ (x := 0) (y := |x|) (by rwa [Int.cast_zero,sub_zero]))
  have h₃ := one_le_mul_of_one_le_of_one_le hL h₂
  have h₄ : L*size t |x| ≤ L*(1+speed)*t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (size_le ht₁ hx₃) (zero_le_one.trans hL)
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left
    (show (t:ℝ) ≤ ((t+t:ℝ≥0):ℝ) from le_add_of_nonneg_right t.coe_nonneg)
    (by have := speed_pos; positivity))
  obtain ⟨ω,η,ν,hω⟩ := outcome ht₀ |x| (h₀ t ht₁) (h₀ _ ht₂)
    (he _ h₃ h₄) (he' _ h₃ h₅)
  have hh := step hω hK hL hH ht hx₂ (abs_nonneg x) (hξ.trans hx)
    hu hu' (hd |x| hx₁) hm
  rw [show 2*|x| = |2*x| by rw [abs_mul,abs_of_pos (by norm_num : (0:ℤ)<2)],
    B_abs,B_abs,error,size,shape_abs] at hh
  exact hh

end
end KPZ.SharpMean
