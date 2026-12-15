module

public import KPZ.Superlinear.Theorem
public import KPZ.Centered.Window
public import KPZ.Fields.PowerBounds

@[expose] public section

namespace KPZ.Fields

open Filter Topology Real
noncomputable section

variable {x y p q a c η : ℝ}

theorem upper_growth :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ 0 < k ∧ ∀ y z : ℝ, 0 < y → y ≤ z → z ≤ 1 →
      loss z ≤ A * (z/y)^k * loss y := by
  obtain ⟨A,hA,h⟩ := Centered.window_tail.doubling
  obtain ⟨k,hk,hu⟩ := Centered.window_tail.upper_power
  refine ⟨A,k,hA,hk,?_⟩
  intro y z hy hyz hz
  have hz' := hy.trans_le hyz
  have ht := h (z/2) (half_pos hz') (by linarith)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  rw [mul_assoc]
  apply ht.trans (mul_le_mul_of_nonneg_left _ hA.le)
  rcases le_or_gt (z/2) y with hl|hl
  · exact (loss_increase (half_pos hz').le hl (hyz.trans hz)).trans
      (le_mul_of_one_le_left (loss_nn hy.le (hyz.trans hz))
        (one_le_pow₀ ((one_le_div hy).mpr hyz)))
  have h₁ : 2*(z/2/y) = z/y := by ring
  rw [← h₁]
  apply hu hy ((one_le_div hy).mpr hl.le)
  · rwa [h₁,div_mul_cancel₀ _ hy.ne']
  rw [abs_of_pos (half_pos hz'),div_mul_cancel₀ _ hy.ne']

theorem loss_powers :
    ∃ (c ζ A : ℝ) (k : ℕ), 0 < c ∧ 0 < ζ ∧ 0 < A ∧ 0 < k ∧
      ∀ y z : ℝ, 0 < y → y ≤ z → z ≤ 1 →
        c*(z/y)^(1+ζ) ≤ loss z / loss y ∧ loss z / loss y ≤ A*(z/y)^k := by
  obtain ⟨c,ζ,hc,hζ,hl⟩ := superlinear_loss
  obtain ⟨A,k,hA,hk,hu⟩ := upper_growth
  refine ⟨c,ζ,A,k,hc,hζ,hA,hk,?_⟩
  intro y z hy hyz hz
  have hh := KPZ.loss_pos hy.ne' (by rw [abs_of_pos hy]; exact hyz.trans hz)
  exact ⟨(le_div_iff₀ hh).mpr (hl _ _ hy hyz hz),(div_le_iff₀ hh).mpr (hu _ _ hy hyz hz)⟩

theorem width_factors (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (h : c*(y/x)^η ≤ q/p) :
    c^η⁻¹ * (p/q)^η⁻¹ ≤ x/y := by
  rw [← mul_rpow hc.le (by positivity),rpow_inv_le_iff_of_pos (by positivity)
    (by positivity) hη,← inv_div q p,← inv_div y x,inv_rpow (by positivity),
    ← div_eq_mul_inv,← one_div ((y/x)^η),div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact h

theorem width_upper (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (h : q/p ≤ c*(y/x)^η) :
    x/y ≤ c^η⁻¹ * (p/q)^η⁻¹ := by
  rw [← mul_rpow hc.le (by positivity),le_rpow_inv_iff_of_pos (by positivity)
    (by positivity) hη,← inv_div q p,← inv_div y x,inv_rpow (by positivity),
    ← div_eq_mul_inv,← one_div ((y/x)^η),div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact h

end
end KPZ.Fields
