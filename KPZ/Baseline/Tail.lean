module

public import KPZ.Baseline.Large

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance

variable {a b : ℝ}

/-- An exponential tail at the diffusive scale, centered at the first level whose
mean hitting time is at least the prescribed duration. -/
theorem tail (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hd : deriv loss a < deriv loss b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ a*t → ∀ k, Anchor t x k →
      ∀ u : ℝ, 1 ≤ u → Except (clocks t) (6*residual u) (Close t x k C u) := by
  obtain ⟨q,hq,hq'⟩ := exists_between hb
  have hc : Cone q := ⟨(ha.trans_lt hab).trans hq,hq'⟩
  have ht := NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0))
  have hm := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((small_tail ha hab hq hc hd).and
    ((shape_tail (hab.trans hb)).and (hm.eventually_ge_atTop 300)))
  let A : ℝ := max T.val 1
  let C := max (9*A+1) (margin q+7)
  have hA : 1 ≤ A := le_max_right _ _
  have hl : 9*A+1 ≤ C := le_max_left _ _
  have hi : margin q+7 ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro t ht x hx k hk u hu
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  by_cases h : T ≤ t ∧ u ≤ √(t:ℝ)
  · obtain ⟨h₁,h₂,h₃⟩ := hT t h.1
    have hs := h₁ x hx k hk
    rcases le_total u ((t:ℝ)^(1/200:ℝ)) with he|he
    · exact (hs _ hu he).imp fun _ hω => hω.mono hu (by linarith)
    have hm' := middle (C := margin q+5) (by linarith [margin_ge hc]) h₃
      (hs _ (one_le_rpow ht' (by norm_num)) le_rfl) (h₂ _ hx) he h.2
    exact hm'.imp fun _ hω => hω.mono hu (by linarith)
  have hp : (t:ℝ) ≤ A * (u * √(t:ℝ)) := by
    rw [not_and_or] at h
    rcases h with h|h
    · have h₀ : (t:ℝ) ≤ A := (NNReal.coe_le_coe.mpr (le_of_not_ge h)).trans (le_max_left _ _)
      exact h₀.trans (le_mul_of_one_le_right (by linarith)
        (one_le_mul_of_one_le_of_one_le hu (one_le_sqrt.mpr ht')))
    have h₀ : (t:ℝ) ≤ u * √(t:ℝ) := by
      simpa only [mul_self_sqrt t.coe_nonneg] using
        mul_le_mul_of_nonneg_right (le_of_not_ge h) (sqrt_nonneg (t:ℝ))
    exact h₀.trans (le_mul_of_one_le_left (by positivity) hA)
  exact (large hk ht' hu hp).imp fun _ hω => hω.mono hu hl

end
end KPZ.Baseline
