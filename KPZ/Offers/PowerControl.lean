module

public import KPZ.Offers.Uniform

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

variable {J : Prizes} {s : ℝ≥0} {δ γ U α σ η ε b X c : ℝ}

open Coordinates Comparison.Endpoint

theorem power_control (hσ : 0 < σ) (b p : ℝ) :
    ∀ᶠ U : ℝ in atTop, ∀ {T : Set ℝ} {s N : ℝ≥0} {J : Prizes},
    T.Countable → 0 ∈ T → (N:ℝ) ∈ T → 1 ≤ s → s ≤ N →
    (N:ℝ)/s ≤ U → (J.indices.card:ℝ) ≤ U^b →
    Except Coordinates.law (U^(-p)) (Control (Band.cuts T) J s N (U^σ/2)) := by
  obtain ⟨m,_,hm⟩ := dominates hσ b
  obtain ⟨k,_,hk⟩ := dominates hσ p
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop hσ).eventually (rapid_control m k)]
    with U hU hh T s N J hT h₀ hN hs hn hu hJ
  have hx := hm _ hU
  apply (hh hT h₀ hN hs hn (hu.trans hx.1) (hJ.trans hx.2)).mono
  have hU₀ := zero_lt_one.trans_le hU
  rw [rpow_neg hU₀.le,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (hk _ hU).2

variable {d : ℝ}

theorem bound_mesh (hU : 1 ≤ U) (hρ : 0 < α)
    (hs : 1 ≤ s) (hN : (N:ℝ) = U*s)
    (hl : 2*U^α ≤ U)
    (hcut : AtCuts J N A (U^α*s) D p)
    (hctrl : ∀ {T : Set ℝ}, T.Countable → 0 ∈ T → (N:ℝ) ∈ T →
      Except Coordinates.law q (Control (Band.cuts T) J s N (U^δ/2)))
    (hp : 0 ≤ p) (hA : A ≤ beta s) :
    Except process (U^(1-α)*p+q)
      (Simultaneous J N A (D+16*U^δ*spatialWidth (Real.toNNReal (U^α*s)))) := by
  have hU₀ := zero_lt_one.trans_le hU
  have hs₀ := NNReal.coe_pos.mpr (zero_lt_one.trans_le hs)
  have hm : 0 < U^α*s := by positivity
  have hn : 2*(U^α*s) ≤ N := by rw [hN,← mul_assoc]; exact mul_le_mul_of_nonneg_right hl s.coe_nonneg
  obtain ⟨l,hl₁,hl₂,G,hG,hg⟩ := mesh hm hn
  have h₁ : (G.card:ℝ) ≤ U^(1-α) := by
    rw [rpow_sub hU₀,rpow_one]
    exact hG.trans_eq (by rw [hN,mul_div_mul_right _ _ hs₀.ne'])
  have h₂ : (s:ℝ) ≤ l := (le_mul_of_one_le_left s.coe_nonneg (one_le_rpow hU hρ.le)).trans hl₁
  have h₃ : spatialWidth (Real.toNNReal (2*l)) ≤ 4*spatialWidth (Real.toNNReal (U^α*s)) := by
    have hu : (Real.toNNReal (U^α*s):ℝ) = U^α*s := Real.coe_toNNReal _ hm.le
    have hv : (Real.toNNReal (2*l):ℝ) = 2*l := Real.coe_toNNReal _ (by linarith)
    apply (width_ratio (NNReal.coe_pos.mp (hu.trans_gt hm))
      (NNReal.coe_le_coe.mp (hu.trans_le ((show U^α*s ≤ 2*l by linarith).trans_eq hv.symm)))).trans
    apply mul_le_mul_of_nonneg_right _ (spatialWidth_pos (NNReal.coe_pos.mp (hu.trans_gt hm))).le
    rw [hu,hv,div_le_iff₀ hm]
    linarith only [hl₂]
  have h₄ (a : ℝ≥0) (ha : a ∈ G) : process.real {ξ | ¬ Encounter.Narrow J a N A D ξ} ≤ p := by
    obtain ⟨ha,hb⟩ := hg.margin _ ha
    exact hcut _ (NNReal.coe_pos.mp (lt_of_lt_of_le (hm.trans_le hl₁) ha))
      ((add_le_add_right hl₁ _).trans hb)
  have h₅ := hctrl (countable_times N l G) (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  apply ((mesh_failure hg h₂ hA h₄ h₅).mono
    (add_le_add_left (mul_le_mul_of_nonneg_right h₁ hp) q)).imp
  intro ξ h d hd θ φ hθ hφ x y hx hy
  apply (h hd hθ hφ hx hy).trans
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ U^δ by positivity)]

end
end KPZ.Offers
