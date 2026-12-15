module

public import KPZ.Response.AnnulusBudget

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open scoped ENNReal

/-- The second moment in (enc-mass) for the full weight.  The clipping
bound at early cuts allows any positive separation of the two lists. -/
theorem encounter_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → (N:ℝ) ≤ (n:ℝ)^2 →
      ∀ (e : Experiment) (gap : ℝ), 0 < gap → e.Admissible ⌊(n:ℝ)^2⌋₊ gap →
        (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal ((n:ℝ)^ε) ^ 2 := by
  obtain ⟨g⟩ := ratio_exists
  obtain ⟨D,p,hD,hp,hG⟩ := global_motion
  obtain ⟨q,_,hc⟩ := cut_control angular_contraction Centered.tail beta_growth superlinear_loss
  have hδ : 0 < ε/6 := by positivity
  obtain ⟨ρ,η,hρ,hη,hl⟩ := lengths g hδ
  obtain ⟨d⟩ := constants g (by norm_num : 0 < 2) hη
  filter_upwards [eventually_ge_atTop 1,hl,hc,feasible g hD hp hρ q,
    eventually_large hρ (eventually_ge_atTop d.start),Grid.budget_small d hδ q,
    motion_failure hD,Truncation.scale_tendsto.eventually_ge_atTop 1]
    with n hn hl hc hF hs hb hM hY N hnN hN e gap hgap he
  obtain ⟨m,r,hm,hr,h₁,h₂,h₃,ht⟩ := hl
  obtain ⟨I⟩ := grid d m N hr (hs _ (h₁.trans h₂))
  obtain ⟨c⟩ := hc
  have hg := hF m r hr h₁ h₂ N hN
  have h₄ := hb m (h₂.trans ((NNReal.coe_le_coe.mpr (hr.mono (Nat.zero_le _))).trans h₃))
  rw [div_mul_cancel₀ _ (by norm_num)] at h₄
  refine (I.controlled (by norm_num) hm hg c hN he hgap ?_ ht h₃).trans
    (ENNReal.pow_le_pow_left (ENNReal.ofReal_le_ofReal h₄))
  intro a
  exact (hG _ (I.extra_countable a) (Set.mem_insert_of_mem _ I.first)
    N (hn.trans hnN) (Set.mem_insert_of_mem _ I.last)
    (Truncation.scale n) hY _).trans hM

variable {N : ℝ≥0} {e : Experiment} {B : ℝ}

/-- Event-weight estimate (plm-weight) on the ordinary Poisson input. -/
theorem weighted_event (h : (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal B ^ 2)
    (F : Set Input) :
    (∫⁻ y in F, totalWeight e N y ∂law) ≤ ENNReal.ofReal B * (law F)^(1/2:ℝ) := by
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq (law.restrict F) Real.HolderConjugate.two_two
    (totalWeight_measurable e N).aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.rpow_two,one_pow,lintegral_const,one_mul,
    Measure.restrict_apply_univ] at h₁
  have hh := (setLIntegral_le_lintegral F _).trans h
  refine h₁.trans (mul_le_mul_left ((ENNReal.rpow_le_rpow hh
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_) _)
  rw [← ENNReal.rpow_natCast_mul]
  norm_num

theorem mass_le (hB : 0 ≤ B)
    (h : (∫⁻ y, totalWeight e N y ^ 2 ∂law) ≤ ENNReal.ofReal B ^ 2) :
    (mass e N).real Set.univ ≤ B := by
  have hh := weighted_event h Set.univ
  rw [Measure.restrict_univ,totalWeight_integral,measure_univ,ENNReal.one_rpow,mul_one] at hh
  rw [Measure.real_def,mass,Trials.weighted,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hs := Experiment.site_lintegral (site_law N) e.combined_measurable
  exact ENNReal.toReal_le_of_le_ofReal hB (hs.trans_le hh)

theorem mass_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℝ≥0 in atTop, ∀ N : ℝ≥0, n ≤ N → (N:ℝ) ≤ (n:ℝ)^2 →
      ∀ (e : Experiment) (gap : ℝ), 0 < gap → e.Admissible ⌊(n:ℝ)^2⌋₊ gap →
        (mass e N).real Set.univ ≤ (n:ℝ)^ε := by
  filter_upwards [encounter_mass hε] with n h N hn hN e gap hgap he
    using mass_le (by positivity) (h N hn hN e gap hgap he)

end Annulus

end Coordinates

end Response

end
end KPZ
