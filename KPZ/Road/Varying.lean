module

public import KPZ.Road.VaryingMean

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Penalty

variable {M : ℕ} {c D s w₀ ε : ℝ}

theorem logarithmic_blocks (hc : 0 < c) (hD : 2 ≤ D) (N : ℕ) :
    ∀ᶠ Λ : ℕ in atTop, ∃ d : ℕ, N ≤ d ∧ 2*d ≤ Λ ∧
      D*d ≤ (log Λ)^2 ∧ 3*log Λ ≤ c*d := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := tendsto_log_atTop.comp ht
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hl
  have hp : 0 < D := by linarith
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (N*c)),hl.eventually (eventually_ge_atTop (D*(3/c+1))),
    he.eventually_le_const zero_lt_one] with Λ hΛ h₁ hn hx hs
  simp only [Function.comp_apply] at h₁ hn hx
  change (log Λ)^2 * exp (-log Λ) ≤ 1 at hs
  rw [exp_neg,exp_log hΛ,← div_eq_mul_inv,div_le_iff₀ hΛ,one_mul] at hs
  let d := ⌈3*log Λ/c⌉₊
  have hd : 3*log Λ ≤ c*d := by
    rw [mul_comm c,← div_le_iff₀ hc]
    exact Nat.le_ceil _
  have hu : (d:ℝ) ≤ (3/c+1)*log Λ := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*log Λ/c)
    unfold d
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  have hm : D*d ≤ (log Λ)^2 := by
    apply (mul_le_mul_of_nonneg_left hu hp.le).trans
    rw [← mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_right hx (by linarith)
  refine ⟨d,?_,?_,hm,hd⟩
  · have h : (N:ℝ) ≤ d := le_of_mul_le_mul_left (by linarith) hc
    exact_mod_cast h
  · have h : 2*(d:ℝ) ≤ Λ :=
      (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg d)).trans (hm.trans hs)
    exact_mod_cast h

theorem price_above_log_sq (hs : Parameters s M) (hw : 0 < w₀) (he : 0 < ε) :
    ∀ᶠ Λ : ℕ in atTop, ∀ n w, Admissible M n w → w₀ ≤ w → (log Λ)^2 ≤ n →
      price Λ s n w ≤ n*(1+s)*Penalty.deficit Λ w + ε*n := by
  obtain ⟨c,hc,N,h⟩ := varying_mean (half_pos he)
  have hp := hs.positive
  let D := 2+24000/(w₀*s)
  have hD : 2 ≤ D := le_add_of_nonneg_right (by positivity)
  obtain ⟨A,hA⟩ := exists_nat_gt (1/(w₀*s))
  filter_upwards [h,logarithmic_blocks hc hD (N+A+1),eventually_gt_atTop 0]
    with Λ h hΛ hl n w ha hw' hn
  obtain ⟨d,hd,hd',hD',hlog⟩ := hΛ
  have hd₀ : 0 < d := by omega
  have hd₁ : d ≤ n := by
    have hl : 1*(d:ℝ) ≤ n := (mul_le_mul_of_nonneg_right (by linarith : 1 ≤ D)
      (Nat.cast_nonneg d)).trans (hD'.trans hn)
    rw [one_mul] at hl
    exact_mod_cast hl
  have hds : 1 ≤ w*s*d := by
    have hu : (A:ℝ) ≤ d := by exact_mod_cast (show A ≤ d by omega)
    have hh := (div_le_iff₀ (by positivity : 0 < w₀*s)).mp (hA.le.trans hu)
    rw [mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw' hp.le)
      (Nat.cast_nonneg _))
  apply price_of_boxes hl hs ha he hd₀ hd₁ hds
  intro m hm hm'
  refine ⟨10*m+1,by omega,?_,h m (by omega) (by omega)
    (hlog.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hc.le)) w ha.upper⟩
  have h₁ : (m:ℝ) ≤ 2*d := by exact_mod_cast hm'
  have h₂ : 1 ≤ (d:ℝ) := by exact_mod_cast hd₀
  have h₃ : 24000*(d:ℝ) ≤ n*(w₀*s) := by
    rw [← div_le_iff₀ (by positivity),← div_mul_eq_mul_div]
    apply le_trans _ (hD'.trans hn)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (Nat.cast_nonneg d)
  push_cast
  linarith [mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ (n:ℝ)*s)]

theorem price_varying (hs : Parameters s M) (hw : 0 < w₀) (he : 0 < ε) :
    ∀ᶠ Λ : ℕ in atTop, ∀ n w, Admissible M n w → w₀ ≤ w → (log Λ)^2 ≤ n →
      (n:ℝ) ≤ 2*(log Λ)^2 → price Λ s n w ≤ n*(1+s)*Penalty.deficit Λ w + ε*n := by
  filter_upwards [price_above_log_sq hs hw he] with Λ h n w ha hw' hn _
  exact h _ _ ha hw' hn

end
end KPZ.Road
