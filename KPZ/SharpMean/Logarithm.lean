module

public import KPZ.SharpMean.Geometry

@[expose] public section

namespace KPZ.SharpMean

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z ξ ξ' q p ε η δ A K M D H C R : ℝ} {t h n : ℝ≥0}
  {x y i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

/-- Absorb the polynomial count of endpoint cells into the gap between
the two exponents, paying a fixed probability for each panel. -/
theorem probability (hC : 1 ≤ C) (hp : 1 ≤ p) (hr : 1 ≤ r) (hδ : 0 < δ)
    (hξ : ξ < ξ') (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ D : ℝ, 1 ≤ D → D ≤ K*t →
      ∃ u : ℝ, 1 ≤ u ∧ u ≤ (t:ℝ)^δ ∧ C*D^r*exp (-u) ≤ 1/20 ∧
        C*u^p*D^ξ ≤ A*D^ξ' := by
  obtain ⟨R,hR,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul C).eventually_le_const
      (by norm_num : C*0 < 1/20))).exists
  have hp' := zero_lt_one.trans_le hp
  let κ := min (δ/2) ((ξ'-ξ)/p)
  have hk : 0 < κ := lt_min (half_pos hδ) (div_pos (sub_pos.mpr hξ) hp')
  have hk' : 0 < δ-κ := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hk'' : κ*p + ξ ≤ ξ' := le_sub_iff_add_le.mp
    ((le_div_iff₀ hp').mp (min_le_right _ _))
  let L := R+r/κ
  have hL : 0 < L := by unfold L; positivity
  have ht : Tendsto (fun t : ℝ≥0 => (t:ℝ)^(δ-κ)) atTop atTop :=
    (tendsto_rpow_atTop hk').comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨C*L^p,by positivity,?_⟩
  filter_upwards [ht.eventually_ge_atTop (L*K^κ),eventually_gt_atTop 0]
    with t h ht D hD hDt
  have hD' := zero_lt_one.trans_le hD
  have h₀ : 1 ≤ R+log D*r := hR.trans
    (le_add_of_nonneg_right (mul_nonneg (log_nonneg hD) (zero_le_one.trans hr)))
  have h₁ : R+log D*r ≤ L*D^κ := by
    rw [show L = R+r/κ from rfl,add_mul,div_mul_eq_mul_div,mul_comm r,← div_mul_eq_mul_div]
    exact add_le_add (le_mul_of_one_le_right (zero_le_one.trans hR) (one_le_rpow hD hk.le))
      (mul_le_mul_of_nonneg_right (log_le_rpow_div hD'.le hk) (zero_le_one.trans hr))
  refine ⟨_,h₀,?_,?_,?_⟩
  · apply h₁.trans
    calc
      _ ≤ L*(K*(t:ℝ))^κ := mul_le_mul_of_nonneg_left (rpow_le_rpow hD'.le hDt hk.le) hL.le
      _ = L*K^κ*(t:ℝ)^κ := by rw [mul_rpow hK.le t.coe_nonneg,mul_assoc]
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right h (rpow_nonneg t.coe_nonneg κ)).trans
        rw [← rpow_add (NNReal.coe_pos.mpr ht),sub_add_cancel]
  · rw [rpow_def_of_pos hD' r,mul_assoc,← exp_add,
      show log D*r + -(R+log D*r) = -R by ring]
    exact he
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans h₀) h₁ hp'.le) (zero_le_one.trans hC))
      (rpow_nonneg hD'.le ξ)).trans
  rw [mul_rpow hL.le (rpow_nonneg hD'.le κ),← rpow_mul hD'.le,← mul_assoc,
    mul_assoc (C*L^p),← rpow_add hD']
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hD hk'') (by positivity)

end
end KPZ.SharpMean
