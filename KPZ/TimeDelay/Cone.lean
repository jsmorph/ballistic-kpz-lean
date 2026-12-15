module

public import KPZ.TimeDelay.Broad

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint

theorem quadratic :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1/2 ∧ ∀ z : ℝ, |z| ≤ δ →
      c*z^2 ≤ loss z ∧ loss z ≤ 4*c*z^2 := by
  obtain ⟨_,_,χ,_,_,_,hχ,_,_,_,_,_,h,_⟩ := loss_coefficient
  have hh := (h.eventually_const_le (show χ/2 < χ by linarith)).and
    (h.eventually_le_const (show χ < 2*χ by linarith))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  refine ⟨χ/2,min (δ/2) (1/2),half_pos hχ,by positivity,min_le_right _ _,?_⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl|hne
  · simp [loss_zero]
  have hs : dist z 0 < δ := by rw [Real.dist_eq,sub_zero]; linarith [hz.trans (min_le_left _ _)]
  obtain ⟨hl,hu⟩ := hd hs (show z ∈ ({0} : Set ℝ)ᶜ from hne)
  have hp := sq_pos_of_ne_zero hne
  exact ⟨(le_div_iff₀ hp).mp hl,((div_le_iff₀ hp).mp hu).trans_eq (by ring)⟩

theorem cone :
    ∃ k K ρ : ℝ, 0 < k ∧ 0 < K ∧ 0 < ρ ∧ ∀ d ε : ℝ, 1/3 < d → 0 < ε →
      ∀ᶠ t : ℝ≥0 in atTop, Except (clocks t) ε (Between t (ρ*t) k K ((t:ℝ)^d)) := by
  obtain ⟨c,δ,hc,hδ,hδ',h⟩ := quadratic
  refine ⟨c/2,6*c,δ/2,by positivity,by positivity,by positivity,?_⟩
  intro d ε hd he
  filter_upwards [relative hd he,eventually_gt_atTop 0] with t ht ht'
  have hp := NNReal.coe_pos.mpr ht'
  apply ht.imp
  intro ω hw i hi j hj
  have h₁ : |(i:ℝ)| ≤ t :=
    hi.trans (mul_le_of_le_one_left hp.le (by linarith))
  have h₂ : |((j:ℝ)-i)/t| ≤ δ := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have h₀ := abs_sub_le (j:ℝ) 0 i
    rw [sub_zero,zero_sub,abs_neg] at h₀
    linarith only [h₀,hi,hj]
  obtain ⟨hl,hu⟩ := h _ h₂
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hw i j h₁ (h₂.trans hδ'))
  have he (u : ℝ) : (t:ℝ)*(u*(((j:ℝ)-i)/t)^2) = u*((j:ℝ)-i)^2/t := by
    field_simp
  have h₅ := mul_le_mul_of_nonneg_left hl hp.le
  have h₆ := mul_le_mul_of_nonneg_left hu hp.le
  rw [he] at h₅ h₆
  unfold Q0 shapeCost at h₃ h₄
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ h₆ ⊢
  constructor <;> linarith only [h₃,h₄,h₅,h₆]

end
end KPZ.TimeDelay
