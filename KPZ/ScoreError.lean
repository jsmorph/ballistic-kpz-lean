module

public import KPZ.Profile

@[expose] public section

namespace KPZ

open Real Filter Topology
open scoped NNReal
noncomputable section

theorem shapeError_sublinear :
    Tendsto (fun t : ℝ => shapeError t / t) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2
  simp only [Function.comp_apply,id_eq,rpow_one,mul_zero] at h
  have hl := h.sqrt
  rw [sqrt_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hp : 0 < t := by linarith
  have he : 2 * (log (2*t) / (2*t)) = (t * log (2*t)) / t^2 := by field_simp
  rw [he,sqrt_div (mul_nonneg hp.le (log_nonneg (by linarith))),sqrt_sq hp.le]
  rfl

theorem shapeError_eventually (c : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t : ℝ in atTop, c * shapeError t ≤ q*t := by
  have h := shapeError_sublinear.const_mul c
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hq),eventually_gt_atTop 0] with t he ht
  exact (div_le_iff₀ ht).mp (by rw [mul_div_assoc]; exact he.le)

theorem shapeError_scaled {t : ℝ} (ht : 2 ≤ t) :
    shapeError (16*t) ≤ 16*shapeError t := by
  have h₁ := shapeError_double ht
  have h₂ := shapeError_double (show 2 ≤ 2*t by linarith)
  have h₃ := shapeError_double (show 2 ≤ 2*(2*t) by linarith)
  have h₄ := shapeError_double (show 2 ≤ 2*(2*(2*t)) by linarith)
  rw [show 16*t = 2*(2*(2*(2*t))) by ring]
  linarith [shapeError_pos (show 1 ≤ t by linarith)]

theorem cast_abs_int (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem speed_le_nine : speed ≤ 9 := by
  apply speed_upper.trans
  have h := exp_bound' zero_le_one (le_refl 1) (show 0 < 2 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold branching
  linarith

theorem score_mean_error {t : ℝ} (ht : 2 ≤ t) {x : ℤ} (hx : |(x : ℝ)| ≤ t)
    {k : ℕ} (hk : (k : ℝ) ≤ scoreShape x t) :
    mu x k ≤ shape x k + 66560 * shapeError t := by
  have hp : 0 < t := by linarith
  have hr : (radius x k : ℝ) ≤ 16*t := by
    have h := (scoreShape_spec hp hx).2.1
    unfold radius
    push_cast
    rw [cast_abs_int]
    linarith [mul_le_mul_of_nonneg_right speed_le_nine hp.le]
  have hn : (1 : ℝ) ≤ radius x k := by exact_mod_cast radius_pos x k
  linarith [(mean_shape x k).2,(shapeError_mono hn hr).trans (shapeError_scaled ht)]

def timeFactor (A : ℝ) := 12*(A+1)

def scoreFactor (q A : ℝ) := speed * (timeFactor A + 66560) / (1-q)

theorem timeFactor_pos {A : ℝ} (hA : 0 < A) : 0 < timeFactor A := by
  unfold timeFactor
  positivity

theorem scoreFactor_pos {q A : ℝ} (hq : q < 1) (hA : 0 < A) : 0 < scoreFactor q A := by
  have := speed_pos
  have := timeFactor_pos hA
  exact div_pos (by positivity) (sub_pos.mpr hq)

theorem score_margin {q : ℝ} (hq : q < 1) (A t : ℝ) :
    speed * ((timeFactor A + 66560) * shapeError t) =
      (1-q) * (scoreFactor q A * shapeError t) := by
  unfold scoreFactor
  rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr hq).ne']

theorem deviation_error {t A B d : ℝ} (ht : 2 ≤ t) (hB : 0 ≤ B) (hBA : B ≤ (A+1)^2)
    (hd : timeFactor A * shapeError t ≤ t) (hd₀ : 0 < d)
    (hd₁ : d ≤ 4*(t + 2*(timeFactor A * shapeError t))) :
    exp (-((timeFactor A * shapeError t)^2) / d) ≤ t^(-B) := by
  have hp : 0 < t := by linarith
  have hl := log_nonneg (show 1 ≤ t by linarith)
  have hl' := log_le_log hp (show t ≤ 2*t by linarith)
  rw [rpow_def_of_pos hp,neg_div,mul_neg,exp_le_exp,neg_le_neg_iff,le_div_iff₀ hd₀,
    mul_pow,shapeError,sq_sqrt (mul_nonneg hp.le (hl.trans hl'))]
  have hf : 12*B ≤ (timeFactor A)^2 := by unfold timeFactor; nlinarith
  calc
    _ ≤ log t * B * (12*t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 12*B * (t*log t) := by ring
    _ ≤ _ := mul_le_mul hf (mul_le_mul_of_nonneg_left hl' hp.le)
      (mul_nonneg hp.le hl) (sq_nonneg _)

theorem polynomial_error {t A d : ℝ} (ht : 2 ≤ t) (hA : 0 < A)
    (hd : timeFactor A * shapeError t ≤ t) (hd₀ : 0 < d)
    (hd₁ : d ≤ 4*(t + 2*(timeFactor A * shapeError t))) :
    exp (-((timeFactor A * shapeError t)^2) / d) ≤ t^(-(A+1)) :=
  deviation_error ht (by positivity) (by nlinarith) hd hd₀ hd₁

end
end KPZ
