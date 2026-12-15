module

public import KPZ.EnvelopeMarks.Rates
public import KPZ.TimeDelay.Scale

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

open Fields.Contact

variable {α η ρ : ℝ}

theorem Rates.bound (h : Rates α ξ) (ht : 1 ≤ t) (x : ℤ) :
    relative α t x ≤ (1+2*speed)*(t:ℝ)^(1-α) := by
  have ha := (TimeDelay.scale_lower h.positive h.half ht).1
  have hp := (h.allowed ht).time
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  rw [relative,add_mul,one_mul]
  apply add_le_add (one_le_rpow ht₁ (by linarith [h.half]))
  rw [div_le_iff₀ (realScale_pos _ _),mul_assoc]
  refine (B_upper t x).trans ?_
  have hh := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (t:ℝ)^(1-α))
  rw [←rpow_add hp,sub_add_cancel,rpow_one] at hh
  linarith only [mul_le_mul_of_nonneg_left hh speed_pos.le]

theorem Rates.cost_gain (h : Rates α ξ) {ρ η : ℝ}
    (he : ξ ≤ η) (he' : ρ+η ≤ 1)
    (he'' : η = ξ ∨ (1-α)*(η-ξ) ≤ (α-1/3)*(1-ρ-η)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ,
      relative α t x ^ (η-ξ) ≤ K * ratio α t ^ (1-ρ-η) := by
  have hg : 0 ≤ 1-ρ-η := by linarith
  rcases he'' with rfl|he''
  · exact ⟨1,le_rfl,fun t ht x => by
      rw [one_mul,sub_self,rpow_zero]; exact one_le_rpow (h.ratio_one ht) hg⟩
  obtain ⟨C,hC,hc⟩ := cube_bounds
  have hs : 1 ≤ 1+2*speed := by linarith [speed_pos]
  have hj := zero_lt_one.trans_le hs
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨(1+2*speed)^(η-ξ)*C^(1-ρ-η),
    one_le_mul_of_one_le_of_one_le (one_le_rpow hs (sub_nonneg.mpr he)) (one_le_rpow hC hg),?_⟩
  intro t ht x
  have hp := (h.allowed ht).time
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hv := (TimeDelay.scale_lower h.positive h.half ht).1
  have hr := zero_lt_one.trans_le (h.ratio_one ht)
  have hh : (t:ℝ)^(α-1/3) ≤ C*ratio α t := by
    rw [rpow_sub hp,div_le_iff₀ (by positivity)]
    apply hv.trans
    rw [←ratio_eq]
    linarith only [mul_le_mul_of_nonneg_left (hc t ht).2 hr.le]
  refine le_trans (rpow_le_rpow (zero_le_one.trans (relative_one _ _ _)) (h.bound ht x)
    (sub_nonneg.mpr he)) ?_
  rw [mul_rpow hj.le (by positivity),←rpow_mul hp.le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (rpow_le_rpow_of_exponent_le ht₁ he'').trans ?_
  rw [rpow_mul hp.le,←mul_rpow hC₀.le hr.le]
  exact rpow_le_rpow (by positivity) hh hg

theorem Rates.convert (h : Rates α ξ) :
    ∃ η ρ K : ℝ, 1/4 < η ∧ η < 1/2 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ K ∧
      ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ,
        ratio α t ^ ρ * strongCost t η x ≤ K * weight α ξ t x := by
  obtain ⟨η,ρ,hη,hη',he,hρ,he',he''⟩ := h.transfer
  obtain ⟨K,hK,hk⟩ := h.cost_gain he he' he''
  refine ⟨η,ρ,2*K,hη,hη',hρ,by linarith,by linarith,?_⟩
  intro t ht x
  let l := relative α t x
  let r := ratio α t
  have hl : 0 < l := zero_lt_one.trans_le (relative_one _ _ _)
  have hr : 0 < r := zero_lt_one.trans_le (h.ratio_one ht)
  have hb := beta_pos t
  have hv : 0 ≤ 1+B t x/beta t :=
    add_nonneg zero_le_one (div_nonneg (B_nonneg t x) hb.le)
  calc
    _ ≤ r^ρ * (beta t * (r*l)^η) := by
      rw [strongCost]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow hv (h.relative_le ht x) (by linarith)) hb.le) (by positivity)
    _ = r^ρ * (beta t * (r^η * (l^(η-ξ)*l^ξ))) := by
      rw [mul_rpow hr.le hl.le,←rpow_add hl,sub_add_cancel]
    _ ≤ r^ρ * (beta t * (r^η * ((K*r^(1-ρ-η))*l^ξ))) := by
      have hh : l^(η-ξ) ≤ K*r^(1-ρ-η) := hk _ ht _
      gcongr
    _ = (r^ρ*r^η*r^(1-ρ-η))*beta t*(K*l^ξ) := by ring
    _ = 2*K*weight α ξ t x := by
      rw [←rpow_add hr,←rpow_add hr,show ρ+η+(1-ρ-η) = 1 by ring,rpow_one]
      unfold r l weight
      rw [ratio_eq]
      ring

end
end KPZ.EnvelopeMarks
