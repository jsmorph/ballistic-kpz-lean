module

public import KPZ.Response.ScalarExchange
public import KPZ.Response.StepScales

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {t N : ℝ≥0} {m : ℕ} {a c d C D H K : ℝ}

private theorem flat_second_zero (i : ℤ) (h : NormBound (clocks N)
    (windowSup flatIncrement m) 4 H) (hi : i ∈ window 0 m) :
    0 ≤ flatSecond N (flatLevel 0) i ∧ flatSecond N (flatLevel 0) i ≤ H^2 := by
  have h' : NormBound (clocks N) (flatIncrement i) 2 H :=
    (h.down (by norm_num : (2:ENNReal) ≤ 4)).mono_ae
      (measurable_flatIncrement i).aestronglyMeasurable
      (ae_of_all _ fun ω => (le_windowSup flatIncrement hi ω).trans (le_abs_self _))
  unfold flatSecond
  simp_rw [sub_sq_comm (flatLevel 0 _) (flatLevel i _)]
  exact ⟨integral_nonneg fun ω => sq_nonneg _,h'.square_integral.2⟩

theorem flat_reference (ht : 0 < t) (hm : spatialWidth t ≤ 2*m)
    (hw : beta t^2 ≤ K*spatialWidth t) (hK : 0 < K)
    (h : NormBound (clocks N) (windowSup flatIncrement (2*m)) 4 (H*beta t*(t:ℝ)^(d/4))) :
    |flatSecond N (flatLevel 0) (m+m) - flatSecond N (flatLevel 0) m| ≤
      2*m*((H^2*K)*(t:ℝ)^(d/2)) := by
  have h₁ := flat_second_zero (m+m) h (by rw [mem_window]; omega)
  have h₂ := flat_second_zero m h (by rw [mem_window]; omega)
  have h₃ : (H*beta t*(t:ℝ)^(d/4))^2 ≤ 2*m*((H^2*K)*(t:ℝ)^(d/2)) := by
    rw [mul_pow,mul_pow,← rpow_mul_natCast t.coe_nonneg,
      show d/4*(↑(2:ℕ):ℝ) = d/2 by push_cast; ring]
    have hh := hw.trans (mul_le_mul_of_nonneg_left hm hK.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (sq_nonneg H))
      (by positivity : 0 ≤ (t:ℝ)^(d/2))).trans_eq (by ring)
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₁,h₂,h₃]⟩

theorem reference_window (hw : 2 ≤ spatialWidth t)
    (ha : 2 ≤ (t:ℝ)^a) :
    0 < ⌊spatialWidth t⌋₊ ∧ spatialWidth t ≤ 2*(⌊spatialWidth t⌋₊:ℝ) ∧
    (t:ℝ)^(-a)*spatialWidth t ≤ (⌊spatialWidth t⌋₊:ℝ) ∧
    2*⌊spatialWidth t⌋₊ ≤ ⌊(t:ℝ)^a*spatialWidth t⌋₊ := by
  have hm : 0 < ⌊spatialWidth t⌋₊ := Nat.le_floor (by simp; linarith)
  have h₁ := Nat.lt_floor_add_one (spatialWidth t)
  have h₂ : spatialWidth t ≤ 2*(⌊spatialWidth t⌋₊:ℝ) := by linarith
  refine ⟨hm,h₂,?_,Nat.le_floor ?_⟩
  · rw [rpow_neg t.coe_nonneg,inv_mul_le_iff₀ (by linarith)]
    exact h₂.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  · push_cast
    exact mul_le_mul ha (Nat.floor_le (by linarith)) (by positivity) (by linarith)

theorem exchange_rate (ht : 1 ≤ (t:ℝ)) (hC : 0 < C) (hD : 0 < D) (hH : 0 ≤ H) :
    4*(C*(t:ℝ)^(-c)) + 2*(D*(t:ℝ)^(-d))*(H*(t:ℝ)^(d/2)) ≤
      (4*C+2*D*H)*(t:ℝ)^(-min c (d/2)) := by
  have ht₀ := zero_lt_one.trans_le ht
  have he : 2*(D*(t:ℝ)^(-d))*(H*(t:ℝ)^(d/2)) =
      2*D*H*(t:ℝ)^(-(d/2)) := by
    rw [show -(d/2) = -d+d/2 by ring,rpow_add ht₀]
    ring
  rw [he,add_mul,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le ht (neg_le_neg (min_le_left _ _))) (by positivity))
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le ht (neg_le_neg (min_le_right _ _))) (by positivity))

def ScaledExchange (ζ : ℝ) : Prop :=
  ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
    ExchangeAt (t^(1+ζ)) ⌊(t:ℝ)^a * spatialWidth t⌋₊
      ((t:ℝ)^(-a)*spatialWidth t) (C*(t:ℝ)^(-c)*responseScale t)

theorem ScalarExchange.scaled {ζ : ℝ} (h : ScalarExchange ζ) : ScaledExchange ζ := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  refine ⟨a,c,C,ha,hc,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht ht₀ e f he hf
  exact (ht e f he hf).trans (le_mul_of_one_le_right (by positivity) (scale_one ht₀))

theorem ScaledExchange.uniform {ζ : ℝ} (h : ScaledExchange ζ) (hK : 0 < K)
    (hw : ∀ᶠ t : ℝ≥0 in atTop, beta t^2 ≤ K*spatialWidth t) : ScalarExchange ζ := by
  obtain ⟨a,c,C,ha,hc,hC,h⟩ := h
  refine ⟨a,c,C*(1+K),ha,hc,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,hw] with t ht ht₀ hu e f he hf
  exact (ht e f he hf).trans ((mul_le_mul_of_nonneg_left (scale_upper ht₀ hu)
    (by positivity)).trans_eq (mul_right_comm _ _ _))

end Response

end
end KPZ
