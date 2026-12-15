module

public import KPZ.Superlinear.Powers

@[expose] public section

namespace KPZ.Fields

open Filter Topology Real
noncomputable section

variable {x y p q a c η : ℝ}

/-- Both inequalities in (cr-angle), with a common positive exponent. -/
theorem angular_powers :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      ∀ p q : ℝ, 0 < p → p ≤ q → q ≤ loss 1 →
        c*(p/q)^(1-ε) ≤ width p / width q ∧ width p / width q ≤ C*(p/q)^ε := by
  obtain ⟨c,ζ,A,k,hc,hζ,hA,hk,h⟩ := loss_powers
  have hu : 0 < 1+ζ := by positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let ε := min (1-(1+ζ)⁻¹) (k:ℝ)⁻¹
  have he : 0 < ε := lt_min (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))) (by positivity)
  refine ⟨ε,c^((1+ζ)⁻¹),A^((k:ℝ)⁻¹),he,by positivity,by positivity,?_⟩
  intro p q hp hpq hq'
  have hq := hp.trans_le hpq
  have hw := width_pos hp
  have hw' := width_pos hq
  have h₁ := div_pos hp hq
  have h₂ := (div_le_one hq).mpr hpq
  have h₃ := h _ _ hw (width_mono hp.le hq.le hpq) (width_mem hq.le).2
  rw [loss_width hp.le (hpq.trans hq'),loss_width hq.le hq',← rpow_natCast] at h₃
  constructor
  · apply le_trans _ (width_factors hc hp hq hw hw' hu h₃.1)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow_of_exponent_ge h₁ h₂
    linarith only [show ε ≤ 1-(1+ζ)⁻¹ from min_le_left _ _]
  apply (width_upper hA hp hq hw hw' hk' h₃.2).trans
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h₁ h₂
    (min_le_right _ _)) (by positivity)

end
end KPZ.Fields
