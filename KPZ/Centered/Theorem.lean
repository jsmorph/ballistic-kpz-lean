module

public import KPZ.Centered.Induction

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

/-- Telescoping over a mesh preserves the exponent of the normalized mean. -/
theorem strong_uniform_of_tail {ξ A p : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 1/2) (hA : 1 ≤ A)
    (h : ∀ᶠ t : ℝ≥0 in atTop, Concentration t A p (strongCost t ξ)) :
    ∃ C q r δ : ℝ, 1 ≤ C ∧ 1 ≤ q ∧ 1 ≤ r ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ D u : ℝ, 1 ≤ D → 1 ≤ u → u ≤ (t:ℝ)^δ →
        (clocks t).real {ω | ¬ StrongPair t D (C*u^q) ξ ω} ≤ C*D^r*exp (-u) := by
  obtain ⟨R⟩ := regime_exists
  obtain ⟨K,p₀,r,δ,hK,hp₀,hr,hδ,hu⟩ := R.weighted_uniform window_tail
  let q := max p₀ p
  have ha : K ≤ K*A := le_mul_of_one_le_right (zero_le_one.trans hK) hA
  refine ⟨K*A,q,r,δ,hK.trans ha,hp₀.trans (le_max_left _ _),hr,hδ,?_⟩
  filter_upwards [h,hu] with t h hu D u hD hv hv'
  have hw := strong_admissible t hξ.le (by linarith)
  have hc : Concentration t A q (strongCost t ξ) := by
    intro v hv x hx
    have hm : A*v^p*strongCost t ξ x ≤ A*v^q*strongCost t ξ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hv (le_max_right _ _)) (zero_le_one.trans hA)) (hw.pos x).le
    exact (measureReal_mono (fun _ hω => hm.trans_lt hω) (measure_ne_top _ _)).trans (h _ hv x hx)
  rw [mul_assoc K A]
  exact (hu _ hw A q hA (le_max_left _ _) hc D u hD hv hv').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
      (rpow_nonneg (zero_le_one.trans hD) r)) (exp_pos _).le)

theorem strong_uniform :
    ∃ ξ A p r δ : ℝ, 0 < ξ ∧ ξ < 1/2 ∧ 1 ≤ A ∧ 1 ≤ p ∧ 1 ≤ r ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ D u : ℝ, 1 ≤ D → 1 ≤ u → u ≤ (t:ℝ)^δ →
        (clocks t).real {ω | ¬ StrongPair t D (A*u^p) ξ ω} ≤ A*D^r*exp (-u) := by
  obtain ⟨ξ,A,p,hξ,hξ',hA,_,h⟩ := strong_tail
  obtain ⟨C,q,r,δ,hC,hq,hr,hδ,he⟩ := strong_uniform_of_tail (p := p) hξ hξ' hA h
  exact ⟨ξ,C,q,r,δ,hξ,hξ',hC,hq,hr,hδ,he⟩

end
end KPZ.Centered
