module

public import KPZ.Response.Exposure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

variable {x : ℤ} {w : List Move} {D F : History → ℝ≥0∞}

private theorem bounded (B : Box) (t : ℝ≥0) (h : Observed x w D)
    (hf : Increasing F) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hF : ∀ r, F r ≤ c) :
    (∫⁻ r, F (unobserved x w r) * D r ∂historyLaw B t) ≤
      (∫⁻ r, F r ∂historyLaw B t) * (∫⁻ r, D r ∂historyLaw B t) := by
  let G (r : History) := F r / c
  have hg : Increasing G := fun _ _ hr => ENNReal.div_le_div_right (hf hr) _
  have hG : ∀ r, G r ≤ 1 := fun r => (ENNReal.div_le_iff hc hc').mpr (by simpa using hF r)
  have H := mul_le_mul_right (expose B t h hG hg) c
  rw [← mul_assoc,← lintegral_const_mul' _ _ hc',← lintegral_const_mul' _ _ hc'] at H
  simpa only [← mul_assoc,G,ENNReal.mul_div_cancel hc hc'] using H

/-- Exposure against any nonnegative increasing test, including the
exponential moments used for deterministic sequences of panels. -/
theorem integral (B : Box) (t : ℝ≥0) (h : Observed x w D) (hf : Increasing F) :
    (∫⁻ r, F (unobserved x w r) * D r ∂historyLaw B t) ≤
      (∫⁻ r, F r ∂historyLaw B t) * (∫⁻ r, D r ∂historyLaw B t) := by
  let G (n : ℕ) (r : History) := ((n:ℝ≥0∞) ⊓ F (unobserved x w r)) * D r
  have hm : Monotone G := fun _ _ h _ =>
    mul_le_mul_left (inf_le_inf (by exact_mod_cast h) le_rfl) _
  have he (r : History) : F (unobserved x w r) * D r = ⨆ n, G n r := by
    simp only [G,← ENNReal.iSup_mul,← iSup_inf_eq,ENNReal.iSup_natCast,top_inf_eq]
  simp_rw [he]
  rw [lintegral_iSup (fun _ => measurable_of_countable _) hm]
  apply iSup_le
  intro n
  let H (r : History) := (n:ℝ≥0∞) ⊓ F r
  have hi : Increasing H := fun _ _ hr => inf_le_inf le_rfl (hf hr)
  have hH : ∀ r, H r ≤ (n:ℝ≥0∞) + 1 :=
    fun _ => inf_le_left.trans (le_add_of_nonneg_right zero_le_one)
  refine (bounded B t h hi (by simp) (by simp) hH).trans ?_
  exact mul_le_mul_left (lintegral_mono fun _ => inf_le_right) _

end Exposure

end Response

end
end KPZ
