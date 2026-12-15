module

public import KPZ.Fields.PowerBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

variable {r γ : ℝ} {s t : ℝ≥0}

private theorem decay (hr : 0 < r) (hγ' : γ ≤ 1)
    (h : r*2^γ ≤ 1) (n : ℕ) : ((2:ℝ)^(n+1))^γ * r^n ≤ 2 := by
  have h₂ : (2:ℝ)^γ ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num) hγ').trans_eq (rpow_one _)
  have hn : (r*(2:ℝ)^γ)^n ≤ 1 := pow_le_one₀ (by positivity) h
  rw [pow_succ',mul_rpow (by positivity) (by positivity),
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),rpow_mul_natCast (by norm_num),
    mul_assoc,mul_comm _ (r^n),← mul_pow]
  exact (mul_le_of_le_one_right (by positivity) hn).trans h₂

/-- Upper power growth strictly below linear, for both the spatial
width and the fluctuation scale. -/
theorem scale_gain (ha : AngularContraction) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ t : ℝ≥0, s ≤ t →
      ((t:ℝ)/s)^γ * spatialWidth t ≤ 4*((t:ℝ)/s)*spatialWidth s ∧
      ((t:ℝ)/s)^γ * beta t ≤ 4*((t:ℝ)/s)*beta s := by
  obtain ⟨r,hr,hr',h⟩ := ha.geometric
  obtain ⟨d,hd,hd'⟩ := small_exponent hr'
  let γ := min d 1
  have hγ := lt_min hd one_pos
  have hg : r*2^γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by norm_num) (min_le_left _ _)) hr.le).trans hd'.le
  refine ⟨γ,hγ,min_le_right _ _,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with s h hs t ht
  have hs' := NNReal.coe_pos.mpr hs
  have ht' := NNReal.coe_pos.mpr (hs.trans_le ht)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_div hs').mpr (NNReal.coe_le_coe.mpr ht)) (by norm_num : (1:ℝ)<2)
  have hst : dyadic s n ≤ t :=
    NNReal.coe_le_coe.mp (by rw [dyadic_real]; exact (le_div_iff₀ hs').mp hn)
  have hh := decay hr (min_le_right _ _) hg n
  have h₀ := ((mul_le_mul_of_nonneg_right
    (rpow_le_rpow (by positivity) hn'.le hγ.le) (by positivity : 0 ≤ r^n)).trans hh)
  have h₁ := (angularWidth_antitone (hs.trans_le (le_dyadic s n)) hst).trans (h n).1
  have hw : ((t:ℝ)/s)^γ * angularWidth t ≤ 4*angularWidth s := by
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ((t:ℝ)/s)^γ)).trans
    linarith only [mul_le_mul_of_nonneg_right h₀ (angularWidth_pos hs).le]
  have h₂ : ((t:ℝ)/s)^γ * spatialWidth t ≤ 4*((t:ℝ)/s)*spatialWidth s := by
    unfold spatialWidth
    rw [mul_left_comm,mul_assoc (4:ℝ),← mul_assoc ((t:ℝ)/s),div_mul_cancel₀ _ hs'.ne']
    linarith only [mul_le_mul_of_nonneg_left hw ht'.le]
  refine ⟨h₂,?_⟩
  have h₃ := (div_le_div_iff₀ (spatialWidth_pos (hs.trans_le ht)) (beta_pos _)).mp
    (spatialWidth_ratio hs ht).2
  apply le_of_mul_le_mul_left _ (spatialWidth_pos hs)
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ ((t:ℝ)/s)^γ),
    mul_le_mul_of_nonneg_right h₂ (beta_pos s).le]

end Diameter

end Response

end
end KPZ
