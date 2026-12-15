module

public import KPZ.Baseline.Levels

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance

variable {t : ℝ≥0} {a b q u : ℝ} {x : ℤ} {k : ℕ}

def Close (t : ℝ≥0) (x : ℤ) (k : ℕ) (C u : ℝ) (ω : Slice) :=
  |score0 0 x ω - k| ≤ C*u*√(t:ℝ)

theorem small_tail (ha : 0 ≤ a) (hab : a < b) (hbq : b < q) (hq : Cone q)
    (hd : deriv loss a < deriv loss b) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ a*t → ∀ k, Anchor t x k →
      ∀ u : ℝ, 1 ≤ u → u ≤ (t:ℝ)^(1/200:ℝ) →
        Except (clocks t) (6*residual u) (Close t x k (margin q+5) u) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (controlled ha hab hbq hq hd)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 1] with t ht ht₁ x hx k hk u hu hu'
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht₁
  have ht₀ := zero_lt_one.trans_le ht'
  let h := u*√(t:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hd₀ : h ≤ (t:ℝ)^(3/5:ℝ) := by
    unfold h
    rw [sqrt_eq_rpow]
    apply (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ (t:ℝ)^((1:ℝ)/2))).trans
    rw [← rpow_add ht₀]
    exact rpow_le_rpow_of_exponent_le ht' (by norm_num)
  have hl : h ≤ t := hd₀.trans (by
    simpa using rpow_le_rpow_of_exponent_le ht' (by norm_num : (3/5:ℝ) ≤ 1))
  let r : ℝ≥0 := ⟨(t:ℝ)-h,sub_nonneg.mpr hl⟩
  let s : ℝ≥0 := ⟨(t:ℝ)+h,by positivity⟩
  have he : (r:ℝ) + h = t := sub_add_cancel _ _
  have he' : (t:ℝ) + h = s := rfl
  have hst : t ≤ s := NNReal.coe_le_coe.mp (by linarith)
  have he₀ (w : ℝ≥0) (hw : t ≤ w) : 2*exp (-((w:ℝ)^(3/320:ℝ))/24) ≤ 2*residual u := by
    have hv := hu'.trans ((rpow_le_rpow_of_exponent_le ht'
      (by norm_num : (1/200:ℝ) ≤ 3/320)).trans
        (rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr hw) (by norm_num)))
    exact mul_le_mul_of_nonneg_left (exp_monotone (by linarith :
      -((w:ℝ)^(3/320:ℝ))/24 ≤ -u/24)) (by norm_num)
  apply levels hk ha hx ht' hu (h := h) rfl hl he he'
  · exact (hT t ht r (by linarith) (by linarith)).mono (he₀ _ le_rfl)
  have hd' := hd₀.trans (rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr hst) (by norm_num))
  exact (hT s (ht.trans hst) t (NNReal.coe_le_coe.mpr hst)
    (by linarith only [he',hd'])).mono (he₀ _ hst)

end
end KPZ.Baseline
