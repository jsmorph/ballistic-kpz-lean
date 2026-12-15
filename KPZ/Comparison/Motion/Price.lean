module

public import KPZ.Comparison.Motion.Displacement

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}

theorem price (hh : Endpoint.Hypotheses) (hq : Cone q) (hq' : 1/2 ≤ q)
    (he : ε ≤ 1) (hC : 1 ≤ C) (hp : 1 ≤ p) (hD : 1 ≤ D) (hG : 0 ≤ G) :
    ∃ E P : ℝ, C ≤ E ∧ p ≤ P ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline},
      Region q ε A C p H S n r ρ → ∀ {e f : ℝ} {i o : ℤ}, Slab S n e f →
      Near n (H*r^p) i ∨ Near n (H*r^p) o →
      |(o:ℝ)-i| ≤ D*bracket n (spanScale e f) r^G*spatialWidth (spanScale e f) →
      |passage e f i o ρ| ≤ E*costScale n (spanScale e f) r P := by
  obtain ⟨B,F,hB,_,h₀⟩ := estimate_upper hh.window hh.angle hq' he hD hG
  have hs := speed_pos
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  let E := C+B+speed
  let P := max p F
  have hE : C ≤ E := by unfold E; linarith
  have hP : p ≤ P := le_max_left _ _
  refine ⟨E,P,hE,hP,?_⟩
  intro S n r ρ h e f i o hx hi hz
  have h₁ := h.bound hx hi
  let t := spanScale e f
  let R := bracket n t r
  have hb := beta_pos t
  have hr : 1 ≤ R := h.tail.trans (bracket_ge _ _ _)
  have hr' := zero_lt_one.trans_le hr
  have h₂ : 0 ≤ C*costScale n t r p := by change 0 ≤ C*(R^p*beta t); positivity
  have h₃ := estimate_floor hq he h₂ h₁
  have h₄ := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hr hP) hb.le
  have h₅ := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hr
    (show F ≤ P from le_max_right _ _)) hb.le
  have h₆ : 1 ≤ R^P*beta t := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hr (hp'.le.trans hP)) (beta_one_le _)
  have h₇ := mul_le_mul_of_nonneg_left h₄ hc.le
  have h₈ := mul_le_mul_of_nonneg_left h₅ hB.le
  have h₉ := mul_le_mul_of_nonneg_left h₆ hs.le
  have h₁₀ := mul_le_mul_of_nonneg_left h₆ hB.le
  have h₁₁ := mul_le_mul_of_nonneg_left h₆ hc.le
  change |Q0 (duration e f) i o (ρ (e,f))| ≤ (C+B+speed)*(R^P*beta t)
  change -(C*(R^p*beta t)) ≤ _ at h₃
  rw [abs_le]
  refine ⟨by linarith only [h₃,h₇,h₉,h₁₀,hB,hs],?_⟩
  rcases le_total 1 (duration e f) with ht|ht
  · have hv : t = duration e f := max_eq_right ht
    have h₁₂ := h₀ _ hx.duration_pos R hr i o _ _ _ h₂
      (by rw [← hv]; exact hz) h₁
    change _ ≤ B*R^F*beta (duration e f)+C*(R^p*beta t) at h₁₂
    have h₁₃ : beta (duration e f) = beta t := congrArg beta hv.symm
    rw [h₁₃] at h₁₂
    linarith only [h₁₂,h₇,h₈,h₉,hs]
  have h₁₂ : (duration e f:ℝ) ≤ 1 := by exact_mod_cast ht
  have h₁₃ := (show Q0 (duration e f) i o (ρ (e,f)) ≤ _ from
    cost_upper false _ (ρ (e,f)) i o).trans (mul_le_of_le_one_right hs.le h₁₂)
  linarith only [h₁₃,h₉,h₁₀,h₁₁,hB,hc]

end
end KPZ.Comparison.Motion
