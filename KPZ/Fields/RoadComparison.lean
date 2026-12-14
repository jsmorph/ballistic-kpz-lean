module

public import KPZ.Separation.Scales

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Contact
open Separation Real

variable {w b : ℕ → ℝ} {δ c C D R : ℝ} {i j J : ℕ}

def slope (δ C D : ℝ) :=
  log (1+δ) / (2 * (log 2 + D*log 2 + log C))

theorem slope_pos (hδ : 0 < δ) (hC : 1 ≤ C) (hD : 0 ≤ D) : 0 < slope δ C D := by
  have h₁ := log_pos (by linarith : 1 < 1+δ)
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ := log_nonneg hC
  unfold slope
  positivity

theorem log_comparison (h : PriceControl (Sharp δ w) b c C D)
    (hδ : 0 < δ) (hw : ∀ i, 0 < w i) (hm : Antitone w)
    (hij : i ≤ j) (hR : 1 ≤ R)
    (hfloor : ∀ k, i+J ≤ k → k ≤ j → b i ≤ R*b k) :
    log (w (j+1)) - log (w i) ≤ slope δ C D * (J*log 2 + log R - (j-i:ℕ)*log 2) := by
  let A := log 2 + D*log 2 + log C
  let S := Sharp δ w
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ := log_nonneg h.factor
  have h₄ := h.threshold
  have hA : 0 < A := by unfold A; positivity
  have hr := log_nonneg hR
  have hh : balance S C D j ≤ balance S C D i + (J*log 2 + log R) := by
    apply h.count_interval hij
    intro k hk hk'
    rcases le_or_gt (i+J) k with hl|hl
    · have hb := log_le_log (h.pos i) (hfloor k hl hk')
      rw [log_mul (zero_lt_one.trans_le hR).ne' (h.pos _).ne'] at hb
      exact Or.inl (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) h₂.le])
    right
    have hl' : (k:ℝ) ≤ i+J := by exact_mod_cast hl.le
    linarith only [hr,mul_le_mul_of_nonneg_right hl' h₂.le]
  have he : (j-i:ℕ)*log 2 - (J*log 2 + log R) ≤ A*(exceptions S j - exceptions S i) := by
    rw [Nat.cast_sub hij]
    unfold balance exceptions at hh
    unfold A exceptions
    linarith only [hh]
  have hx := mul_le_mul_of_nonneg_left (width_count_interval hδ hw hm hij) hA.le
  have hy := mul_le_mul_of_nonneg_left he (log_nonneg (by linarith : 1 ≤ 1+δ))
  change _ ≤ log (1+δ) / (2*A) * _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hx,hy]

variable {a : PriceScales} {Λ : ℕ}

def comparisonExponent (a : PriceScales) (C D : ℝ) :=
  slope a.δ C D * log 2 / (-log a.f)

theorem comparisonExponent_pos (a : PriceScales) (hC : 1 ≤ C) (hD : 0 ≤ D) :
    0 < comparisonExponent a C D :=
  div_pos (mul_pos (slope_pos a.spacing.pos hC hD) (log_pos (by norm_num)))
    (neg_pos.mpr (log_neg a.factor a.small))

theorem rate_shift (a : PriceScales) (i n : ℕ) : a.rate (i+n) = a.f^n * a.rate i := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc,a.rate_succ,ih,pow_succ',mul_assoc]

theorem rate_ratio (a : PriceScales) (hij : i ≤ j) : a.rate j / a.rate i = a.f^(j-i) := by
  rw [div_eq_iff (a.rate_pos _).ne',← rate_shift,Nat.add_sub_of_le hij]

theorem road_comparison (hw : Widths Λ a.f w)
    (h : PriceControl (Sharp a.δ w) b c C D)
    (hij : i ≤ j) (hR : 1 ≤ R)
    (hfloor : ∀ k, i+J ≤ k → k ≤ j → b i ≤ R*b k) :
    w (j+1) / w (i+1) ≤
      exp (slope a.δ C D * (J*log 2)) / a.f * R^(slope a.δ C D) *
        (a.rate j / a.rate i)^(comparisonExponent a C D) := by
  have hh := log_comparison h a.spacing.pos hw.pos hw.anti hij hR hfloor
  have hf := a.factor
  have h₁ := log_le_log (mul_pos hf (hw.pos i)) (hw.ratio i)
  rw [log_mul hf.ne' (hw.pos _).ne'] at h₁
  have h₂ : (log a.f) * comparisonExponent a C D = -(slope a.δ C D * log 2) := by
    have h₃ := (log_neg hf a.small).ne
    unfold comparisonExponent
    field_simp
  have hr := zero_lt_one.trans_le hR
  rw [rate_ratio a hij,← log_le_log_iff (div_pos (hw.pos _) (hw.pos _)) (by positivity),
    log_div (hw.pos _).ne' (hw.pos _).ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (exp_pos _).ne' hf.ne',log_exp,log_rpow hr,log_rpow (by positivity),log_pow]
  linarith only [hh,h₁,congrArg (· * ((j-i:ℕ):ℝ)) h₂]

end Contact

end
end KPZ.Fields
