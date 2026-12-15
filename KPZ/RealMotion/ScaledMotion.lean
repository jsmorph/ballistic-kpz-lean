module

public import KPZ.RealMotion.Restrictions

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α : ℝ} {T : ℝ≥0}

/-- The simultaneous conclusions of Lemmas 19.3 and 19.5 under the compact
restriction with time radius T n and spatial radius T W(n). -/
structure Bounds (T : ℝ≥0) (α C : ℝ) (n : ℝ≥0) (r : ℝ) (ρ : Timeline) : Prop where
  localize : ∀ {a d u : ℝ} {i o j : ℤ}, Admissible T α n a d i o ρ →
    Route a u i j ρ → Route u d j o ρ →
    passage a u i j ρ + passage u d j o ρ ≤ passage a d i o ρ + beta n →
    Near n (C*r^C) j
  portion : ∀ {a d e f : ℝ} {i o j k : ℤ} {y Δ : ℝ}, Admissible T α n a d i o ρ →
    Piece a d e f i o j k y Δ ρ → Δ ≤ beta (spanScale e f) →
    |(k:ℝ)-j| ≤ C*bracket n (spanScale e f) r^C*spatialWidth (spanScale e f) ∧
    |y| ≤ C*bracket n (spanScale e f) r^C*beta (spanScale e f)
  perturb : ∀ {a d a' d' : ℝ} {i o i' o' : ℤ} {h : ℝ≥0}, 1 ≤ h →
    Window T α n a d i → Near n T o → Window T α n a' d' i' → Near n T o' →
    |a'-a| ≤ h → |d'-d| ≤ h → |(i':ℝ)-i| ≤ spatialWidth h → |(o':ℝ)-o| ≤ spatialWidth h →
    |passage a' d' i' o' ρ - passage a d i o ρ| ≤ C*bracket n h r^C*beta h

private theorem rescale (hT : 1 ≤ T) (hα : 0 < α) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hD : (C+1)*(T:ℝ)^C ≤ D)
    (hc : Control (size T α) C (T*n) r ρ) : Bounds T α D n r ρ := by
  have hn' := zero_lt_one.trans_le hn
  have hT' : 1 ≤ (T:ℝ) := hT
  have ht : n ≤ T*n := le_mul_of_one_le_left hn'.le hT
  have hs : ((T*n:ℝ≥0):ℝ) ≤ T*(n:ℝ) := by rw [NNReal.coe_mul]
  have hp := zero_le_one.trans hC
  have hCT : C*(T:ℝ) ≤ D := by
    have h₁ : (T:ℝ) ≤ (T:ℝ)^C := by simpa using rpow_le_rpow_of_exponent_le hT' hC
    exact (mul_le_mul (by linarith) h₁ T.coe_nonneg (by linarith)).trans hD
  have hCD := (le_mul_of_one_le_right hp hT').trans hCT
  constructor
  · intro a d u i o j h hv hw hh
    have h₁ := (hc.localized (h.problem hT hα hn')).2.2 u (Set.mem_univ _) j hv hw
      (by linarith only [hh,beta_mono hn' ht,beta_pos n])
    unfold Near at h₁ ⊢
    calc
      _ ≤ C*r^C*((T:ℝ)*spatialWidth n) := h₁.trans (mul_le_mul_of_nonneg_left
        (compare_width (hn'.trans_le ht) hn' hT' hs) (by positivity))
      _ = C*T*r^C*spatialWidth n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (power_mono hr (by positivity) hCT hCD)
        (spatialWidth_pos hn').le
  · intro a d e f i o j k y Δ h hb hΔ
    have h₁ := h.problem hT hα hn'
    have hu := Allowance.of_le (hn.trans ht) hr h₁ hb.portion hΔ
    have h₂ := Moving.cost hc.move h₁ hb.portion hu hb.minimum hb.budget hc.coherent hr hC
    have h₃ := (hc.move h₁ hb.portion hu).1
    have h₄ := fee_scale hT' hs (spanScale e f) hr hC hD
    have h₅ := (power_mono (hr.trans (bracket_ge _ _ _)) hp
      (le_add_of_nonneg_right zero_le_one) le_rfl).trans h₄
    exact ⟨h₃.trans (mul_le_mul_of_nonneg_right h₅ (spatialWidth_pos (spanScale_pos _ _)).le),
      h₂.trans (mul_le_mul_of_nonneg_right h₄ (beta_pos _).le)⟩
  · intro a d a' d' i o i' o' h hh hv ho hw ho' ha hd hi hj
    have h₁ := hc.perturb hh
      ⟨hv.fixed hT hα hn' ho,hw.fixed hT hα hn' ho',ha,hd,hi,hj⟩
    have h₂ := (power_mono (hr.trans (bracket_ge _ _ _)) hp
      (le_add_of_nonneg_right zero_le_one) le_rfl).trans (fee_scale hT' hs h hr hC hD)
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (beta_pos _).le)

theorem scaled_motion (hT : 1 ≤ T) (hα : 0 < α) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℝ≥0, 1 ≤ n → ∀ r : ℝ, 1 ≤ r →
      ∀ (b : ℤ) (s : ℝ), Except process (D*exp (-r))
        (fun ρ => Bounds T α D n r (slab (T*n) (center b s ρ))) := by
  have hT' : 1 ≤ (T:ℝ) := hT
  obtain ⟨C,hC,h⟩ := motion (A := size T α) (hT'.trans (le_max_left _ _))
  let D := (C+1)*(T:ℝ)^C
  have hD : C ≤ D := (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right
    (by linarith) (one_le_rpow hT' (zero_le_one.trans hC)))
  refine ⟨D,hC.trans hD,fun n hn r hr b s => ?_⟩
  apply (((h (T*n) (one_le_mul_of_one_le_of_one_le hT hn) r hr).pull (center_law b s)).mono
    (mul_le_mul_of_nonneg_right hD (exp_pos _).le)).imp
  exact fun _ => rescale hT hα hn hr hC le_rfl

end
end KPZ.RealMotion
