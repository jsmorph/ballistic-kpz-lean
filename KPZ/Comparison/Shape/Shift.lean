module

public import KPZ.Comparison.Shape.Joint

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

theorem weight_shift (hn : 0 < n) (t : ℝ≥0) (x y r : ℝ) :
    weight n t y r ≤ weight n t x r + log (1+|y-x|/spatialWidth n) := by
  have hw := spatialWidth_pos hn
  have hx : 0 ≤ |x|/spatialWidth n := by positivity
  have hz : 0 ≤ |y-x|/spatialWidth n := by positivity
  have hv : |y|/spatialWidth n ≤ |x|/spatialWidth n+|y-x|/spatialWidth n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by simpa using abs_add_le x (y-x)) hw.le
  have he := Real.log_le_log (by positivity : 0 < 2+|y|/spatialWidth n)
    (show 2+|y|/spatialWidth n ≤ (2+|x|/spatialWidth n)*(1+|y-x|/spatialWidth n)
      by linarith only [hv,hz,mul_nonneg hx hz])
  rw [Real.log_mul (by positivity) (by positivity)] at he
  unfold weight
  linarith

theorem width_double (hn : 0 < n) (ht : 0 < t) (h : (t:ℝ) ≤ 2*n) :
    spatialWidth t ≤ 2*spatialWidth n := by
  have hw := spatialWidth_pos hn
  rcases le_total t n with h'|h'
  · linarith only [spatialWidth_mono ht h',hw]
  have h₁ := (div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (spatialWidth_pos ht)).mp
    (spatialWidth_ratio hn h').1
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr hn)
  linarith only [h₁,mul_le_mul_of_nonneg_left h hw.le]

theorem log_site (hw : WindowTail) (hq : Cone q) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n t : ℝ≥0, 1 ≤ n → 1 ≤ t → (t:ℝ) ≤ 2*n →
      ∀ a : ℝ, 0 < a → a ≤ t → ∀ x y r : ℝ, 1 ≤ r →
      max (weight n t x r) (weight n t y r) ≤
        A*min (weight n t x r) (weight n t y r)+2*log (1+bill q a (y-x)/beta t) := by
  obtain ⟨L,hL,h⟩ := hq.distance hw
  let A := 1+2*L
  have hA : 1 ≤ A := by unfold A; linarith
  have hl := zero_lt_one.trans_le hL
  refine ⟨A,hA,?_⟩
  intro n t hn ht ht' a ha ha' x y r hr
  have hn₀ := zero_lt_one.trans_le hn
  have ht₀ := zero_lt_one.trans_le ht
  have hw := spatialWidth_pos hn₀
  have hw' := spatialWidth_pos ht₀
  have hb := beta_pos t
  let U := 1+bill q a (y-x)/beta t
  have hu : 1 ≤ U := le_add_of_nonneg_right (div_nonneg (hq.bill_nonneg ha.le _) hb.le)
  have hu' := zero_lt_one.trans_le hu
  have hA' := zero_lt_one.trans_le hA
  have h₁ : |y-x|/spatialWidth t ≤ L*U :=
    (h t ht _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right (hq.bill_decreasing ha ha' _) hb.le)) hl.le)
  have h₂ : |y-x|/spatialWidth n ≤ 2*(L*U) := by
    rw [div_le_iff₀ hw]
    linarith only [(div_le_iff₀ hw').mp h₁,
      mul_le_mul_of_nonneg_left (width_double hn₀ ht₀ ht') (mul_pos hl hu').le]
  have h₃ := Real.log_le_log (by positivity : 0 < 1+|y-x|/spatialWidth n)
    (show 1+|y-x|/spatialWidth n ≤ A*U by unfold A; linarith only [h₂,hu])
  rw [Real.log_mul hA'.ne' hu'.ne'] at h₃
  have h₄ := weight_shift hn₀ t x y r
  have h₅ := weight_shift hn₀ t y x r
  rw [abs_sub_comm x y] at h₅
  have h₆ := hr.trans (weight_ge hn₀ t x r)
  have h₇ := hr.trans (weight_ge hn₀ t y r)
  have h₈ := le_mul_of_one_le_right (sub_nonneg.mpr hA) (le_min h₆ h₇)
  have h₉ := log_le_sub_one_of_pos hA'
  have h₁₀ := log_nonneg hu
  change _ ≤ _ + 2*log U
  rcases le_total (weight n t x r) (weight n t y r) with he|he
  · rw [min_eq_left he] at h₈ ⊢
    rw [max_eq_right he]
    linarith only [h₃,h₄,h₈,h₉,h₁₀]
  rw [min_eq_right he] at h₈ ⊢
  rw [max_eq_left he]
  linarith only [h₃,h₅,h₈,h₉,h₁₀]

end
end KPZ.Comparison.Shape
