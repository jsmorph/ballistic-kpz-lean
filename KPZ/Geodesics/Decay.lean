module

public import KPZ.Geodesics.Trace

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {a₀ d₀ u₀ v₀ w₀ : ℤ} {Z : ℤ → ℤ}
  {v : ℝ} {Y : Model K B R C p r L}

theorem spatial_decay (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ T N : ℝ≥0, 1 ≤ T → T ≤ N →
      bracket N T r^p*spatialWidth T ≤ D*((T:ℝ)/N)^α*spatialWidth N := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨c,η,hc,hη,h⟩ := error_decay beta_growth hp'
  let W := r+log 3+log 2
  have hw : 1 ≤ W := by
    unfold W
    linarith only [hr,log_nonneg (by norm_num : (1:ℝ) ≤ 3),log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨c*W^p,η,by have := zero_lt_one.trans_le hw; positivity,hη,?_⟩
  intro T N ht hn
  have ht' := zero_lt_one.trans_le ht
  have hn' := ht'.trans_le hn
  have hw' := spatialWidth_pos hn'
  have hb := beta_pos N
  have h₀ := h N T N hn' ht hn 0 r hr
  have h₁ : Shape.weight N N 0 r = W := by
    simp [Shape.weight,W,div_self (NNReal.coe_pos.mpr hn').ne',show (2:ℝ)+1 = 3 by norm_num]
  have h₂ : bracket N T r ≤ Shape.weight N T 0 r :=
    le_add_of_nonneg_right (log_two_add (by simp))
  have h₃ := rpow_le_rpow (zero_le_one.trans (hr.trans (bracket_ge _ _ _))) h₂ hp'.le
  have h₄ := (mul_le_mul_of_nonneg_right h₃ (beta_pos _).le).trans h₀
  rw [errorScale,h₁,rpow_neg (by positivity),← inv_rpow (by positivity),inv_div] at h₄
  have h₅ := (div_le_div_iff₀ hw' hb).mp (spatialWidth_ratio ht' hn).2
  apply le_of_mul_le_mul_right _ hb
  have h₆ := zero_lt_one.trans_le (hr.trans (bracket_ge N T r))
  linarith only [mul_le_mul_of_nonneg_right h₄ hw'.le,
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ bracket N T r^p)]

theorem spatial_modulus (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ (Y : Model K B R C p r L) (T : ℝ≥0), 1 ≤ T → T ≤ Y.n →
      ∀ z : ℝ, |z| ≤ C*bracket (horizon K Y.n) T r^p*spatialWidth T →
      |z|/Y.w ≤ D*((T:ℝ)/Y.n)^α := by
  obtain ⟨D,α,hD,hα,h⟩ := spatial_decay hp hr
  have hb := zero_lt_one.trans_le hB
  have hc := zero_lt_one.trans_le hC
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  refine ⟨C*D*(K*B),α,by positivity,hα,?_⟩
  intro Y T ht hn z hz
  have h₀ := horizon_ge hK Y.n
  have h₁ := h T _ ht (hn.trans h₀)
  have h₂ : (T:ℝ)/horizon K Y.n ≤ (T:ℝ)/Y.n :=
    div_le_div_of_nonneg_left T.coe_nonneg Y.positive
      (by rw [← NNReal.coe_natCast]; exact NNReal.coe_le_coe.mpr h₀)
  have h₃ := rpow_le_rpow (by positivity) h₂ hα.le
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left h₃ hD.le) (Y.scale hK)
    (spatialWidth_pos (Y.positive'.trans_le h₀)).le (by positivity)
  rw [div_le_iff₀ Y.law.width]
  linarith only [hz,mul_le_mul_of_nonneg_left (h₁.trans h₄) hc.le]

theorem Model.duration_ratio (Y : Model K B R C p r L) (h : Y.time u < Y.time v) :
    (duration (Y.time u) (Y.time v):ℝ)/Y.n = Y.stamp v-Y.stamp u := by
  rw [span (Int.cast_le.mpr h.le),Y.time_diff,mul_div_cancel_right₀ _ Y.positive.ne']

end
end KPZ.Geodesics
