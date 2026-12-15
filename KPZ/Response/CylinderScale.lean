module

public import KPZ.Response.CylinderLaw

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Fields Diameter
open Ramp (Prices)

variable {u r : ℝ≥0} {A H ρ ε : ℝ}

theorem scale (hr : 0 < r) (hu : 0 < u) (hu' : u ≤ 1) :
    (u:ℝ)*spatialWidth r ≤ spatialWidth (u*r) ∧ spatialWidth (u*r) ≤ spatialWidth r ∧
      (u:ℝ)*beta r ≤ beta (u*r) ∧ beta (u*r) ≤ beta r := by
  have h₁ := mul_pos hu hr
  have h₂ : u*r ≤ r := mul_le_of_le_one_left r.coe_nonneg hu'
  obtain ⟨hw,hb⟩ := spatialWidth_ratio h₁ h₂
  have hh := hw.trans hb
  rw [NNReal.coe_mul,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr hr).ne'] at hw hh
  exact ⟨(le_div_iff₀ (spatialWidth_pos hr)).mp hw,spatialWidth_mono h₁ h₂,
    (le_div_iff₀ (beta_pos _)).mp hh,beta_mono h₁ h₂⟩

theorem strip_scale (hu : 0 < u) (hu' : u ≤ 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hε : 0 < ε) (A H : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ a : ℝ≥0, a+u*r ≤ r →
    ∀ (P : Prices) (E : Box) (z : ℤ) (L : ℝ), L ≤ σ*beta r →
      law.real {y | three y E r a (a+u*r) ∈
        divided P E (speed*((a:ℝ)+u*r-a)-(A+2*H)*beta r) L z (radius r ρ)} ≤ ε := by
  let C := max 1 (max 3 (A+2*H) / (u:ℝ))
  have hC : 1 ≤ C := le_max_left _ _
  have hu₀ := NNReal.coe_pos.mpr hu
  have hh : max 3 (A+2*H) ≤ C*(u:ℝ) := (div_le_iff₀ hu₀).mp (le_max_right _ _)
  have h₁ := (le_max_left _ _).trans hh
  have h₂ := (le_max_right _ _).trans hh
  obtain ⟨θ,hθ,hs⟩ := strip_probability hρ hC hε
  refine ⟨θ*u,mul_pos hθ hu₀,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hu).eventually hs,eventually_gt_atTop 0]
    with r ht hr a ha P E z L hL
  · obtain ⟨hw,hw',hb,_⟩ := scale hr hu hu'
    have hR : ρ * spatialWidth (u*r) ≤ radius r ρ := by
      apply le_trans _ (Nat.le_ceil _)
      linarith only [mul_le_mul_of_nonneg_left hw' hρ.le,mul_pos hρ (spatialWidth_pos hr)]
    have hR' : radius r ρ ≤ 2 * span C (u*r) := by
      apply le_trans _ (show span C (u*r) ≤ 2*span C (u*r) by omega)
      apply Nat.ceil_le_ceil
      have he := mul_le_of_le_one_left (spatialWidth_pos hr).le hρ'
      linarith only [he,mul_le_mul_of_nonneg_right h₁ (spatialWidth_pos hr).le,
        mul_le_mul_of_nonneg_left hw (zero_le_one.trans hC)]
    have h₃ : (A+2*H)*beta r ≤ C*beta (u*r) := by
      linarith only [mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC),
        mul_le_mul_of_nonneg_right h₂ (beta_pos r).le]
    apply divided_bound (lt_add_of_pos_right a (mul_pos hu hr)) ha P E _ L z _ hε.le
    intro hB F
    rw [add_tsub_cancel_left]
    apply ht _ hR hR' z E hB F
    · exact hL.trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hb hθ.le))
    · rw [NNReal.coe_mul,add_sub_cancel_left]
      exact sub_le_sub_left h₃ _

end Cylinder

end Coordinates

end Response

end
end KPZ
