module

public import KPZ.SharpMean.Uniform
public import KPZ.Response.Unfavorable.Interpolated

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

open Fields.Contact

theorem lower_scale {α : ℝ} (hα : 0 ≤ α) (ht : 1 ≤ t) :
    beta t ≤ 2*realScale α t := by
  let i := Nat.log 2 ⌊(t:ℝ)⌋₊
  obtain ⟨_,h₁,h₂,_⟩ := Fields.Contact.bracket_scale hα ht
  have hd : t ≤ 2*(2:ℝ≥0)^i := by rw [← pow_succ']; exact h₁
  exact (beta_twice (by positivity) (zero_lt_one.trans_le ht) hd).trans
    (mul_le_mul_of_nonneg_left ((beta_le_amplitude α i).trans h₂) zero_le_two)

theorem interpolate {s : ℝ} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hs : 0 < s) (hb : beta t ≤ 2*s)
    (h : 0 ≤ shapeCost t 0 x) :
    error t x ξ ≤ 2*(s*(1+shapeCost t 0 x / s)^ξ) := by
  have he : s*(1+shapeCost t 0 x / s)^ξ = s^(1-ξ)*(s+shapeCost t 0 x)^ξ := by
    have h₁ : s+shapeCost t 0 x = s*(1+shapeCost t 0 x / s) := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ hs.ne']
    rw [h₁,mul_rpow hs.le (by positivity),← mul_assoc,← rpow_add hs,sub_add_cancel,rpow_one]
  rw [he,factored h]
  have hp := beta_pos t
  have hd : beta t + shapeCost t 0 x ≤ 2*(s+shapeCost t 0 x) := by linarith
  refine (mul_le_mul (rpow_le_rpow hp.le hb (sub_nonneg.mpr hξ'))
    (rpow_le_rpow (by positivity) hd hξ) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_rpow zero_le_two hs.le,mul_rpow zero_le_two (by positivity),mul_mul_mul_comm,
    ← rpow_add (by norm_num : (0:ℝ) < 2),sub_add_cancel,rpow_one]

/-- Lemma 19.1 at all real durations, including the dyadic (cr-env) amplitudes.
The bound is uniform in the interpolation exponent for a fixed interior cone. -/
theorem sharp_mean (hq : q < 1) (hξ : 1/4 < ξ) (hξ' : ξ < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ α : ℝ, 0 ≤ α → ∀ t : ℝ≥0, 1 ≤ t →
      ∀ x : ℤ, |(x:ℝ)| ≤ q*t →
        |B t x - shapeCost t 0 x| ≤ C*realScale α t*(1+shapeCost t 0 x / realScale α t)^ξ := by
  obtain ⟨K,hK,h⟩ := uniform hq hξ hξ'
  refine ⟨K*2,by linarith,fun α hα t ht x hx => ?_⟩
  have hh := shape_nn (zero_lt_one.trans_le ht) (x := 0) (y := x)
    (by rw [Int.cast_zero,sub_zero]; exact hx.trans (mul_le_of_le_one_left t.coe_nonneg hq.le))
  apply (h t ht x hx).trans
  rw [mul_assoc (K*2),mul_assoc K]
  exact mul_le_mul_of_nonneg_left (interpolate (by linarith : 0 ≤ ξ) (by linarith)
    (realScale_pos _ _) (lower_scale hα ht) hh) (zero_le_one.trans hK)

end
end KPZ.SharpMean
