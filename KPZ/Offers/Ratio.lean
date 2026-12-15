module

public import KPZ.Offers.Width

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {J : Prizes} {s : ℝ≥0} {δ γ U α σ η ε b X c : ℝ}

open Comparison.Endpoint Coordinates

theorem uniform_ratio (b : ℝ) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ {s N t : ℝ≥0} {J : Prizes} {A : ℝ}, 1 ≤ s →
      (N:ℝ) = U*s → U^(1-ρ)*s ≤ (t:ℝ) → (J.indices.card:ℝ) ≤ U^b → 0 ≤ A → A ≤ beta s →
      SmallInterval J N A (U^(-δ)) ∧
        Except process (U^(-δ)) (Simultaneous J N A (U^(-δ)*spatialWidth t)) := by
  obtain ⟨c,η,hc,hη,hg⟩ := beta_growth
  let ε := min (η/4) (1/4)
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ η/4 := min_le_left _ _
  have he₂ : ε ≤ 1/4 := min_le_right _ _
  obtain ⟨v,σ,hv,hσ,hcut⟩ := one_cut he (by linarith) b
  obtain ⟨ρ,δ,hρ,hρ',hd,hd',hmesh⟩ := mesh_rates hσ hη hc he₁
  refine ⟨ρ,δ,hρ,hρ',hd,?_⟩
  filter_upwards [eventually_ge_atTop 1,power_control hd b 1,hcut,hmesh]
    with U hU hh hcut hm s N t J A hs hN ht hJ hA hA'
  have hU₀ := zero_lt_one.trans_le hU
  have hs₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have hsN : s ≤ N := NNReal.coe_le_coe.mp ((le_mul_of_one_le_left s.coe_nonneg hU).trans_eq hN.symm)
  have hu : (N:ℝ)/s ≤ U := by rw [hN,mul_div_cancel_right₀ _ hs₀.ne']
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
  have hW := mesh_width hU hs (by linarith : 0 < 1-2*ρ) hρ hd hc hη hg h₂ h₃
    (show U^((1-2*ρ)+ρ)*s ≤ (t:ℝ) by rwa [show (1-2*ρ)+ρ = 1-ρ by ring])
  obtain ⟨h₅,h₆⟩ := hcut hs hN hJ hA
    (hA'.trans (le_mul_of_one_le_left (beta_pos _).le (one_le_rpow hU hv.le)))
  refine ⟨fun τ => (h₅ τ).trans (rpow_le_rpow_of_exponent_le hU (neg_le_neg hd')),?_⟩
  have h₇ := h₆.mono (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hU (show ε ≤ 1-2*ρ by linarith)) s.coe_nonneg)
  have hx := bound_mesh hU (by linarith : 0 < 1-2*ρ) hs hN h₁ h₇
    (fun hT h₀ ht => hh hT h₀ ht hs hsN hu hJ) (by positivity) hA'
  apply (hx.mono h₄).imp
  intro ξ h d hd θ φ hθ hφ x y hx hy
  exact (h hd hθ hφ hx hy).trans hW

end
end KPZ.Offers
