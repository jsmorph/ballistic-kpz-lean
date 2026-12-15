module

public import KPZ.Response.LateScale
public import KPZ.Response.EarlyMass
public import KPZ.Response.LocalTrials

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus Marks Experiment
open scoped ENNReal

variable {n N : ℝ≥0} {d C D ζ : ℝ}

theorem combine (hn : 1 ≤ (n:ℝ)) (hd : d ≤ 1) (hC : 0 < C) :
    ENNReal.ofReal ((n:ℝ)^(d/4)) * (ENNReal.ofReal (C*(n:ℝ)^(-d)))^(1/2:ℝ) +
        ENNReal.ofReal (((n:ℝ)^1)⁻¹) + ENNReal.ofReal (((n:ℝ)^1)⁻¹) ≤
      ENNReal.ofReal ((C^(1/2:ℝ)+1+1)*(n:ℝ)^(-(d/4))) := by
  have hn₀ := zero_lt_one.trans_le hn
  have h₁ : ((n:ℝ)^1)⁻¹ ≤ (n:ℝ)^(-(d/4)) := by
    rw [pow_one,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn (by linarith)
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    mul_rpow hC.le (by positivity),mul_left_comm,← rpow_mul hn₀.le,
    ← rpow_add hn₀,show d/4+ -d*(1/2) = -(d/4) by ring]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h₁])

theorem rare_cut (hn : 8 ≤ (n:ℝ)) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (hC : 1 ≤ C) (h : ∀ t : ℝ≥0, (t:ℝ) ≤ (n:ℝ)^2 →
      (clocks t).real (Truncation.badSlope n D) ≤ C*(n:ℝ)^10*exp (-Truncation.scale n))
    (a : ℝ) (ha : a ∈ Set.Ioc ((N:ℝ)/2) N) :
    (cutsLaw N a).real (Truncation.exception n 0 D) ≤
      4*(3+C)*(n:ℝ)^10*exp (-Truncation.scale n) := by
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha.1.le
  have ht : a.toNNReal ≤ N := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ ha₀]; exact ha.2)
  simpa only [Real.coe_toNNReal _ ha₀] using Experiment.exception_at_cut hn ht hN hC h

/-- The first estimate in (enc-late) in expectation, for any sufficiently
small radius exponent and any positive separation of the lists. -/
theorem encounter_late (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ∃ b d C : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < d ∧ 0 < C ∧
      ∀ᶠ n : ℝ≥0 in atTop, ∀ a ≤ b, ∀ (e : Experiment) (g : ℝ), 0 < g →
        e.Admissible ⌊(n:ℝ)^a*spatialWidth n⌋₊ g →
        let N := n^(1+ζ)
        timeMass N (Set.Ioc ((N:ℝ)/2) N) e.combined ≤ ENNReal.ofReal (C*(n:ℝ)^(-d)) := by
  obtain ⟨b,d,C,hb,hb',hd,hd',hC,hq⟩ := quiet_rates hζ hζ'
  obtain ⟨u,K,_,hK,hs⟩ := Truncation.slope_control angular_contraction Centered.tail
    beta_growth superlinear_loss
  obtain ⟨v,_,hi⟩ := Truncation.integrated angular_contraction Centered.tail
    beta_growth superlinear_loss
  let r := max u v
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hε : 0 < d/4 := by positivity
  refine ⟨b,d/4,C^(1/2:ℝ)+1+1,hb,hb',hε,by positivity,?_⟩
  filter_upwards [ht.eventually_ge_atTop 8,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    horizon hζ hζ',hq,encounter_mass hε,hs,hi 1,polylog_slack zero_lt_one r,
    Annulus.log_absorb zero_lt_one zero_lt_one r,Truncation.decay (6*(4*(3+K))) 1]
    with n hn hl hN hq hm hs hi hL hL' hd a ha e g hg he
  change 8 ≤ (n:ℝ) at hn
  change 1 ≤ log (n:ℝ) at hl
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have he' := he.widen hn₁ (ha.trans hb')
  let N := n^(1+ζ)
  let L := (log (n:ℝ))^r
  have hℓ : L ≤ beta n := hL n (by exact_mod_cast hn₁) (by rw [rpow_one])
  rw [one_mul,rpow_one] at hL'
  obtain ⟨D,hD,hD',h₁⟩ := hs
  have h₂ : 4+3*D ≤ L := hD' _ (le_max_left _ _)
  have h₃ := total_bound hn he he' hg hD h₂ (hq a ha L hℓ) (rare_cut hn hN.2.2 hK h₁)
    (hm N hN.1 hN.2.2 e g hg he')
  have h₄ := hi L (rpow_le_rpow_of_exponent_le hl (le_max_right _ _)) N hN.2.2 e g he'
  have h₅ := clipped_small hn₁ hN.2.2 (show 0 < 4*(3+K) by linarith) hL' (by linarith) hd
  exact h₃.trans ((add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h₅)) h₄).trans
    (combine hn₁ hd' hC))

end Late

end Response

end
end KPZ
