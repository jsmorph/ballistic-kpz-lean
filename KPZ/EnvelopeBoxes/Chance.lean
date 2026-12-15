module

public import KPZ.EnvelopeBoxes.Halves

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

theorem probable {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x y : ℤ) (a : ℝ), Aimed n x y a →
      (grid 1 n).real {ω | ¬Passage ω {x} {y} (K*a)} ≤ δ := by
  obtain ⟨C,hC,hd⟩ := good_offer (by norm_num : (3/4:ℝ) < 1)
    (show 0 < δ/3 by positivity)
  let D := 2+C
  have hD : 1 ≤ D := by unfold D;linarith
  obtain ⟨A⟩ := Centered.regime_exists
  obtain ⟨R,hR,h⟩ := A.A.high_savings (by decide : 0 < 2) (show 0 < δ/3 by positivity)
  obtain ⟨I,hI⟩ := eventually_atTop.mp (h.and A.envelope)
  have hK := zero_lt_one.trans_le A.hK
  refine ⟨D+2*R*A.K,le_add_of_le_of_nonneg hD (by positivity),?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually
    (hd.and (Centered.dyadic_time I)), Aimed.shape, eventually_ge_atTop 96] with n hn hshape hlarge x y a ha
  obtain ⟨hd,i,hi,h₁,h₂⟩ := hn
  rw [NNReal.coe_natCast] at h₁ h₂
  have hn' : n ≤ 2 * Dyad.duration i := by
    rw [← Nat.cast_le (α := ℝ)]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Dyad.cast_duration] using h₂
  obtain ⟨he,hb⟩ := hI i hi
  have hs := (beta_mono (by positivity : 0 < (2:ℝ≥0)^i)
    (show (2:ℝ≥0)^i ≤ n by exact_mod_cast h₁)).trans ha.beta_le
  have hu := hb.trans (mul_le_mul_of_nonneg_left hs hK.le)
  have hv := he n hn' {x} Set.univ (Or.inl (short_singleton (Dyad.radius_pos _ _).le _))
  have hw := he n hn' Set.univ {y} (Or.inr (short_singleton (Dyad.radius_pos _ _).le _))
  have hp : 1-δ/3 ≤ (clocks n).real (offers n {x} {y} (D*a)) := by
    rw [offers_singleton]
    apply hd x y (by simpa using ha.interior hlarge)
    unfold D
    linarith only [hshape _ _ _ ha,mul_le_mul_of_nonneg_left ha.beta_le (zero_le_one.trans hC)]
  have h₃ := hp.trans (passage_chance n {x} {y} _ (R*Contact.amplitude A.α i))
  have h₄ : D*a + 2*(R*Contact.amplitude A.α i) ≤ (D+2*R*A.K)*a := by
    linarith only [mul_le_mul_of_nonneg_left hu hR.le]
  change (grid 1 n).real {ω | Passage ω {x} {y} _}ᶜ ≤ _
  rw [probReal_compl_eq_one_sub (passage_measurable _ _ _)]
  have h₅ := measureReal_mono (μ := grid 1 n)
    (show {ω | Passage ω {x} {y} (D*a + 2*(R*Contact.amplitude A.α i))} ⊆
      {ω | Passage ω {x} {y} ((D+2*R*A.K)*a)} from fun _ hp => hp.mono h₄)
    (measure_ne_top _ _)
  linarith only [hv,hw,h₃,h₅]

end
end KPZ.EnvelopeBoxes
