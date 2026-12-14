module

public import KPZ.Spread.Variance
public import KPZ.Separation.Diagonal

@[expose] public section

namespace KPZ

open MeasureTheory Real Spread
open scoped NNReal
noncomputable section

/-- Theorem 16.1.  The exponent B is any shape separation exponent at least two. -/
theorem power_spread {c B κ : ℝ} (hc : 0 < c) (hb : 2 ≤ B)
    (h : ∀ u : ℝ, |u| ≤ 1 → c*|u|^B ≤ loss u) (hk : 0 < κ) (hk' : κ < 1/(2*B)) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      (∀ t : ℝ≥0, 2 ≤ (t:ℝ) → ∀ z r : ℝ, 0 ≤ r →
        (clocks t).real {ω | z ≤ (height 0 ω:ℝ) ∧ (height 0 ω:ℝ) ≤ z+r} ≤
          C*(1+r)*(t:ℝ)^(-κ/2)) ∧
      ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → a*(t:ℝ)^κ ≤ heightVariance t := by
  obtain ⟨C,hC,hh⟩ := all_times hk (atom_decay hc hb hk hk' h)
  have hi := intervals hC hh
  obtain ⟨a,ha,hv⟩ := hi.variance hk hC
  exact ⟨C,a,hC,ha,hi,hv⟩

theorem Separation.PowerSeparated.spread (hs : Separation.PowerSeparated) :
    ∃ κ C a : ℝ, 0 < κ ∧ 0 < C ∧ 0 < a ∧ Concentration κ C ∧
      ∀ t : ℝ≥0, 2 ≤ (t:ℝ) → a*(t:ℝ)^κ ≤ heightVariance t := by
  obtain ⟨c,B,hc,hB,h⟩ := hs
  have hp : 0 < max 2 B := by positivity
  obtain ⟨κ,hk,hk'⟩ := exists_between (show (0:ℝ) < 1/(2 * max 2 B) by positivity)
  refine ⟨κ,?_⟩
  have he (u : ℝ) (hu : |u| ≤ 1) : c*|u|^(max 2 B) ≤ loss u := by
    apply le_trans _ (h u hu)
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) hu (le_max_right _ _)
        (fun _ e => (hp.ne' e).elim)) hc.le
  obtain ⟨C,a,hC,ha,hi,hv⟩ := power_spread hc (le_max_left _ _) he hk hk'
  exact ⟨C,a,hk,hC,ha,hi,hv⟩

end
end KPZ
