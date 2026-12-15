module

public import KPZ.Offers.PowerControl

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {J : Prizes} {s : ℝ≥0} {δ γ U α σ η ε b X c : ℝ}
variable {ρ : ℝ}

theorem AtCuts.mono {d l : ℝ} (h : AtCuts J N A d D p) (hl : d ≤ l) :
    AtCuts J N A l D p := fun a ha ht =>
  h a ha ((add_le_add_right hl _).trans ht)

theorem mesh_width (hU : 1 ≤ U) (hs : 1 ≤ s) (hα : 0 < α) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hc : 0 < c) (hη : 0 < η)
    (hg : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → c*((t:ℝ)/s)^η ≤ beta t/beta s)
    (hw : U^ε ≤ c*U^(α*η)) (hd : 17*U^(2*δ) ≤ c*U^(ρ*η))
    (ht : U^(α+ρ)*s ≤ (t:ℝ)) :
    U^ε*spatialWidth s + 16*U^δ*spatialWidth (Real.toNNReal (U^α*s)) ≤
      U^(-δ)*spatialWidth t := by
  let M := Real.toNNReal (U^α*s)
  have hU₀ := zero_lt_one.trans_le hU
  have hs₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have hm : (M:ℝ) = U^α*s := Real.coe_toNNReal _ (by positivity)
  have hsM : s ≤ M := NNReal.coe_le_coe.mp
    ((le_mul_of_one_le_left s.coe_nonneg (one_le_rpow hU hα.le)).trans_eq hm.symm)
  have hM₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le (hs.trans hsM))
  have hu : U^ρ*M ≤ (t:ℝ) := by
    rw [hm,← mul_assoc,← rpow_add hU₀,add_comm ρ]
    exact ht
  have hMt : M ≤ t := NNReal.coe_le_coe.mp
    ((le_mul_of_one_le_left M.coe_nonneg (one_le_rpow hU hρ.le)).trans hu)
  have h₁ := width_order hs hsM hg
  rw [hm,mul_div_cancel_right₀ _ hs₀.ne',← rpow_mul hU₀.le] at h₁
  have h₂ : U^ε*spatialWidth s ≤ spatialWidth M :=
    (mul_le_mul_of_nonneg_right hw (spatialWidth_pos (zero_lt_one.trans_le hs)).le).trans h₁
  have h₃ := width_order (hs.trans hsM) hMt hg
  have h₄ := spatialWidth_pos (zero_lt_one.trans_le (hs.trans hsM))
  have h₅ := (mul_le_mul_of_nonneg_left (rpow_le_rpow (rpow_nonneg hU₀.le ρ)
    ((le_div_iff₀ hM₀).mpr hu) hη.le) hc.le)
  rw [← rpow_mul hU₀.le] at h₅
  have h₆ := (mul_le_mul_of_nonneg_right (hd.trans h₅) h₄.le).trans h₃
  rw [rpow_neg hU₀.le,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  rw [two_mul,rpow_add hU₀] at h₆
  change (U^ε*spatialWidth s + 16*U^δ*spatialWidth M)*U^δ ≤ _
  have h₇ := h₂.trans (le_mul_of_one_le_left h₄.le (one_le_rpow hU hδ.le))
  linarith only [h₆,mul_le_mul_of_nonneg_right h₇ (show 0 ≤ U^δ by positivity)]

theorem mesh_rates (hσ : 0 < σ) (hη : 0 < η) (hc : 0 < c)
    (he : ε ≤ η/4) : ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < δ ∧ δ ≤ σ ∧
    ∀ᶠ U : ℝ in atTop, 2*U^(1-2*ρ) ≤ U ∧ U^ε ≤ c*U^((1-2*ρ)*η) ∧
      17*U^(2*δ) ≤ c*U^(ρ*η) ∧ U^(1-(1-2*ρ))*U^(-σ)+U^(-1:ℝ) ≤ U^(-δ) := by
  let ρ := min (1/8) (σ/4)
  let δ := min ρ (ρ*η/4)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : ρ ≤ 1/8 := min_le_left _ _
  have h₂ : ρ ≤ σ/4 := min_le_right _ _
  have h₃ : δ ≤ ρ := min_le_left _ _
  have h₄ : δ ≤ ρ*η/4 := min_le_right _ _
  refine ⟨ρ,δ,hρ,h₁,hd,by linarith,?_⟩
  have h₅ : ε < (1-2*ρ)*η := by linarith only [mul_le_mul_of_nonneg_right h₁ hη.le,hη,he]
  filter_upwards [eventually_ge_atTop 1,absorbs (by linarith : 1-2*ρ < 1) 2,
    grow h₅ hc 1,grow (by linarith : 2*δ < ρ*η) hc 17,
    absorbs (by linarith : -2*ρ < -δ) 2] with U hU hu hv hw hh
  rw [rpow_one] at hu
  rw [one_mul] at hv
  refine ⟨hu,hv,hw,?_⟩
  rw [← rpow_add (zero_lt_one.trans_le hU)]
  rw [two_mul] at hh
  exact (add_le_add (rpow_le_rpow_of_exponent_le hU (by linarith))
    (rpow_le_rpow_of_exponent_le hU (by linarith))).trans hh

end
end KPZ.Offers
