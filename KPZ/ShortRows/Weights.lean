module

public import KPZ.ShortRows.Price

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Comparison.Endpoint Comparison.Shape Comparison.Motion
open Response Response.Coordinates Response.Coordinates.Band Response.Coordinates.Annulus

variable {p B C E m R D Y : ℝ} {s r t : ℝ≥0} {i j : ℤ}

theorem bracket_shift {v : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (hv : s ≤ v)
    (hY : log (2+(r:ℝ)/s) ≤ Y) :
    bracket r t Y ≤ bracket v t (2*Y) := by
  have hs' := NNReal.coe_pos.mpr hs
  have ht' := NNReal.coe_pos.mpr ht
  have hr := r.coe_nonneg
  have h₁ : 0 < 2+(r:ℝ)/s := by positivity
  have h₂ : 0 < 2+(v:ℝ)/t := by positivity
  have h₃ : (r:ℝ)/t ≤ (r:ℝ)/s*((v:ℝ)/t) := by
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right ht']
    apply le_trans _ (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hv)
      (show 0 ≤ (r:ℝ)/s by positivity))
    exact (div_mul_cancel₀ _ hs'.ne').symm.le
  have h₄ : 2+(r:ℝ)/t ≤ (2+(r:ℝ)/s)*(2+(v:ℝ)/t) := by
    linarith only [h₃,show 0 ≤ (r:ℝ)/s by positivity,show 0 ≤ (v:ℝ)/t by positivity]
  have h₅ := Real.log_le_log (by positivity) h₄
  rw [Real.log_mul h₁.ne' h₂.ne'] at h₅
  unfold bracket
  linarith

theorem bracket_panel (hs : 0 < s) (ht : 0 < t) (hu : (s:ℝ)/4 ≤ t)
    (hY : log (2+(r:ℝ)/s) ≤ Y) (hY' : 1 ≤ Y) :
    bracket r t Y ≤ 8*Y := by
  have hi := bracket_shift hs ht le_rfl hY
  have hj : (s:ℝ)/t ≤ 4 := (div_le_iff₀ (NNReal.coe_pos.mpr ht)).mpr (by linarith)
  have hk := Real.log_le_sub_one_of_pos (show 0 < 2+(s:ℝ)/t by positivity)
  unfold bracket at hi ⊢
  linarith

theorem error_panels (hp : 1 ≤ p) :
    ∃ E : ℝ, 0 < E ∧ ∀ ⦃s r t : ℝ≥0⦄, 1 ≤ s → 1 ≤ t →
      ∀ ⦃m Y : ℝ⦄, 1 ≤ m → (t:ℝ) ≤ m*s → log (2+(r:ℝ)/s) ≤ Y → 1 ≤ Y →
      costScale r t Y p ≤ m*(E*Y^p*beta s) := by
  obtain ⟨D,hD,h⟩ := cost_scale_bound beta_growth (zero_lt_one.trans_le hp)
  refine ⟨D*2^p,by positivity,?_⟩
  intro s r t hs ht m Y hm hu hY hY'
  let M : ℝ≥0 := ⟨m,zero_le_one.trans hm⟩
  have hM : 1 ≤ M := hm
  have hv : s ≤ M*s := le_mul_of_one_le_left (zero_le_one.trans hs) hM
  have hv' := hs.trans hv
  have ht' : t ≤ M*s := by rwa [← NNReal.coe_le_coe,NNReal.coe_mul]
  have h₁ := bracket_shift (zero_lt_one.trans_le hs) (zero_lt_one.trans_le ht) hv hY
  have h₂ := h _ _ hv' ht
    (ht'.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) (2*Y) (by linarith)
  have h₃ : costScale r t Y p ≤ costScale (M*s) t (2*Y) p := by
    apply mul_le_mul_of_nonneg_right _ (beta_pos _).le
    exact Real.rpow_le_rpow ((zero_le_one.trans hY').trans (bracket_ge r t Y)) h₁
      (zero_le_one.trans hp)
  have h₄ := beta_scale_upper (zero_lt_one.trans_le hs) hM
  rw [costScale,mul_rpow (by norm_num) (zero_le_one.trans hY')] at h₂
  refine h₃.trans (h₂.trans ?_)
  have := zero_lt_one.trans_le hY'
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ D*(2^p*Y^p) by positivity)
  exact h₅.trans_eq (by change _*(m*_) = _; ring)

end
end KPZ.ShortRows
