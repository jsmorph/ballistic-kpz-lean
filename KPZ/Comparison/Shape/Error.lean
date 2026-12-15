module

public import KPZ.Comparison.Shape.Sandwich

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

def spanScale (a d : ℝ) : ℝ≥0 := max 1 (duration a d)

theorem spanScale_one (a d : ℝ) : 1 ≤ spanScale a d := le_max_left _ _

theorem spanScale_pos (a d : ℝ) : 0 < spanScale a d := zero_lt_one.trans_le (spanScale_one _ _)

theorem Frame.weight_le (hf : Frame n M a d l j k) (hM : 4 ≤ M) (ha : a < d)
    (hr : 1 ≤ r) (hx : weight n (spanScale a d) x r ≤ R) :
    weight n (tick l) x r ≤ (1+2*M)*R := by
  have hn := (tick_pos l).trans_le hf.size
  have hm : 1 ≤ 2*M := by linarith
  have hh := (hf.time_bounds hM ha).2
  have h₁ := weight_transfer hn (tick_pos l) hh (spanScale_pos _ _) hm x r
  have h₂ := (hr.trans (weight_ge hn _ _ _)).trans hx
  unfold spanScale at hx
  linarith only [hx,h₁,h₂,log_le_sub_one_of_pos (zero_lt_one.trans_le hm),
    le_mul_of_one_le_right (zero_le_one.trans hm) h₂]

theorem Frame.error (hf : Frame n M a d l j k) (hM : 4 ≤ M) (ha : a < d)
    (hr : 1 ≤ r) (hp : 0 ≤ p) (hx : weight n (spanScale a d) x r ≤ R) :
    errorScale n (tick l) x r p ≤ ((1+2*M)*R)^p*beta (spanScale a d) := by
  have hn := (tick_pos l).trans_le hf.size
  have h₁ := Real.rpow_le_rpow (zero_le_one.trans (hr.trans (weight_ge hn _ _ _)))
    (hf.weight_le hM ha hr hx) hp
  have h₂ := beta_mono (tick_pos l) (hf.time_bounds hM ha).1
  exact mul_le_mul h₁ h₂ (beta_pos _).le
    ((Real.rpow_nonneg (zero_le_one.trans (hr.trans (weight_ge hn _ _ _))) p).trans h₁)

theorem elevated_estimate (hq : Cone q) (he : 0 < ε) (hm : Margins q ε v η M)
    (hD : M ≤ D) (hp : 1 ≤ p) (hR : 1 ≤ R) (ha : a < d)
    (hb : Between v η M (D*((1+2*M)*R)) (D*(((1+2*M)*R)^p*beta (spanScale a d)))
      a d (tick l) i o ρ) :
    Estimate q ε (duration a d) ((2+priceFactor q)*D*(1+2*M)^p*R)
      ((2+priceFactor q)*D*(1+2*M)^p*R^p*beta (spanScale a d)) i o (ρ (a,d)) := by
  have hM := hm.scale
  have hm' : 1 ≤ 1+2*M := by linarith
  have hD' : 0 < D := by linarith
  have hR' := zero_lt_one.trans_le hR
  have hf := zero_lt_one.trans_le hm'
  have hu := one_le_mul_of_one_le_of_one_le hm' hR
  have hh (u : ℝ) (hu : 1 ≤ u) : u ≤ u^p := by
    simpa using rpow_le_rpow_of_exponent_le hu hp
  have h₁ := hD.trans (le_mul_of_one_le_right hD'.le hu)
  have h₂ := (hh _ hu).trans
    (le_mul_of_one_le_right (by positivity) (beta_one_le (spanScale a d)))
  have h₃ := hb.estimate hq he hm h₁ (mul_le_mul_of_nonneg_left h₂ hD'.le)
    (NNReal.coe_pos.mpr (tick_pos _)) ha
  apply h₃.mono
  · rw [← mul_assoc D,← mul_assoc,← mul_assoc]
    have hq' : 2 ≤ 2+priceFactor q := le_add_of_nonneg_right (zero_le_one.trans hq.price_one)
    have h₄ := hh _ hm'
    gcongr
  · rw [mul_rpow hf.le hR'.le]
    have h₄ := beta_pos (spanScale a d)
    calc
      _ = priceFactor q*D*(1+2*M)^p*R^p*beta (spanScale a d) := by ring
      _ ≤ _ := by gcongr; linarith

end
end KPZ.Comparison.Shape
