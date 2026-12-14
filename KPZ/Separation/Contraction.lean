module

public import KPZ.Separation.Counting

@[expose] public section

namespace KPZ.Separation

open Real
noncomputable section

/-- The paper's width at index i is w (i+1). -/
def Sharp (δ : ℝ) (w : ℕ → ℝ) (i : ℕ) : Prop :=
  w i ≤ (1+δ)*w (i+1) ∧ w (i+1) ≤ (1+δ)*w (i+2)

variable {w β : ℕ → ℝ} {δ b C D : ℝ}

theorem width_count_interval (hδ : 0 < δ) (hw : ∀ i, 0 < w i) (hm : Antitone w)
    {a k : ℕ} (ha : a ≤ k) :
    log (1+δ) * (exceptions (Sharp δ w) k - exceptions (Sharp δ w) a) ≤
      2 * (log (w a) - log (w (k+1))) := by
  have hstep (i : ℕ) : log (w (i+1)) ≤ log (w i) :=
    log_le_log (hw _) (hm (Nat.le_succ _))
  have hdrop (i : ℕ) (h : ¬ w i ≤ (1+δ) * w (i+1)) :
      log (1+δ) + log (w (i+1)) ≤ log (w i) := by
    rw [← log_mul (by positivity) (hw _).ne']
    exact log_le_log (by have := hw (i+1); positivity) (lt_of_not_ge h).le
  have he (i : ℕ) (hi : a ≤ i) :
      log (1+δ) * (exceptions (Sharp δ w) i - exceptions (Sharp δ w) a) ≤
        2 * log (w a) - log (w i) - log (w (i+1)) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [sub_self,mul_zero]
      linarith [hstep a]
    | succ i _ ih =>
      rw [exceptions,count_succ,Nat.cast_add,Nat.cast_one]
      rw [exceptions] at ih
      split
      · linarith [hstep i,hstep (i+1)]
      next h =>
        rcases not_and_or.mp h with h|h
        · linarith [hdrop i h,hstep (i+1)]
        · linarith [hstep i,hdrop (i+1) h]
  exact (he k ha).trans (by linarith [hstep k])

theorem width_count (hδ : 0 < δ) (hw : ∀ i, 0 < w i) (hm : Antitone w)
    (h₀ : w 0 ≤ 1) (k : ℕ) :
    log (1+δ) * exceptions (Sharp δ w) k ≤ -2 * log (w (k+1)) := by
  have h := width_count_interval hδ hw hm (Nat.zero_le k)
  rw [exceptions_zero,sub_zero] at h
  linarith [log_nonpos (hw 0).le h₀]

def exponent (δ C D : ℝ) :=
  log 2 * log (1+δ) / (4 * (log 2 + D*log 2 + log C))

theorem exponent_pos (hδ : 0 < δ) (hC : 1 ≤ C) (hD : 0 ≤ D) :
    0 < exponent δ C D := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hd := log_pos (by linarith : 1 < 1 + δ)
  have hc := log_nonneg hC
  unfold exponent
  positivity

theorem PriceControl.width_bound (h : PriceControl (Sharp δ w) β b C D)
    (hδ : 0 < δ) (hw : ∀ i, 0 < w i) (hm : Antitone w) (h₀ : w 0 ≤ 1)
    (k : ℕ) (hprice : log (β 0) - log b ≤ k * log 2 / 2) :
    w (k+1) ≤ exp (-(exponent δ C D * k)) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hd := log_pos (by linarith : 1 < 1 + δ)
  have hc := log_nonneg h.factor
  have hD := h.threshold
  let A := log 2 + D * log 2 + log C
  have hA : 0 < A := by unfold A; positivity
  have he : k * log 2 / 2 ≤ A * exceptions (Sharp δ w) k := by
    have hb := (h.count_bound k).trans hprice
    unfold balance exceptions at hb
    unfold A exceptions
    linarith
  have hl := mul_le_mul_of_nonneg_left (width_count hδ hw hm h₀ k) hA.le
  rw [← log_le_iff_le_exp (hw _)]
  change log (w (k+1)) ≤ -(log 2 * log (1+δ) / (4*A) * k)
  rw [div_mul_eq_mul_div,← neg_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right he hd.le]

end
end KPZ.Separation
