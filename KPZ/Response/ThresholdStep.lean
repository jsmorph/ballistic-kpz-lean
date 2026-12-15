module

public import KPZ.Response.FreeSegment

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {p : ℝ → ℝ} {H A α d C m D L δ : ℝ}

private theorem squaring (hp : Antitone p) (hα : 0 < α) (hα' : α ≤ 1)
    (hd : 0 ≤ d) (hs : p A ≤ α * exp (-1)) (hl : exp (-C) ≤ p H)
    {n : ℕ} (hf : A + n*d ≤ H) (hw : C < 2^n) :
    ∃ h, A ≤ h ∧ h ≤ H ∧ p (h-d)^2 ≤ α*p h := by
  by_contra! hn
  have h (i : ℕ) (hi : i ≤ n) : p (A+i*d) ≤ α * exp (-(2^i)) := by
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      have ht : A + (i.succ:ℝ)*d ≤ H := le_trans (by gcongr) hf
      have he := hn _ (le_add_of_nonneg_right (by positivity)) ht
      rw [Nat.cast_succ,show A + (i+1:ℝ)*d - d = A+i*d by ring] at he
      rw [Nat.cast_succ]
      have hb : 0 ≤ p (A+i*d) := (exp_pos _).le.trans (hl.trans (hp (le_trans
        (by gcongr; omega) hf)))
      apply le_of_mul_le_mul_left _ hα
      refine he.le.trans ((pow_le_pow_left₀ hb (ih (by omega)) 2).trans_eq ?_)
      rw [pow_succ (2:ℝ) i,show -(2^i*2:ℝ) = -(2^i) + -(2^i) by ring,exp_add]
      ring
  have he := (hl.trans (hp hf)).trans (h _ le_rfl)
  exact (exp_lt_exp.mpr (neg_lt_neg hw)).not_ge
    (he.trans (mul_le_of_le_one_left (exp_pos _).le hα'))

private theorem enough_steps (hC : 0 < C) (hm : 0 < m) (hL : 0 < L) (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, D+n*m ≤ L*(k:ℝ)^δ ∧ C*k < 2^n := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let a := L*log 2/(2*m)
  have ha : 0 < a := by unfold a; positivity
  have he := (isLittleO_log_rpow_atTop hδ).bound ha
  have hf := (tendsto_rpow_atTop hδ).eventually_ge_atTop
    ((log C*m + 2*m*log 2 + D*log 2)/a/m)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
    tendsto_natCast_atTop_atTop.eventually hf,
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hδ).eventually_ge_atTop (D/L)),
    eventually_gt_atTop 0] with k hk hk' hD hk₀
  have hk'' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hc : 0 < C*k := by positivity
  let n := ⌊L*(k:ℝ)^δ/m-D/m⌋₊
  simp only [Real.norm_eq_abs,abs_of_pos (show 0 < (k:ℝ)^δ by positivity)] at hk
  have hl := (div_le_iff₀ ha).mp ((div_le_iff₀ hm).mp hk')
  have h₀ : a*m = L*log 2/2 := by unfold a; field_simp
  have hu : (log C+log k)*m + 2*m*log 2 + D*log 2 ≤ L*(k:ℝ)^δ*log 2 := by
    linarith only [hl,mul_le_mul_of_nonneg_right ((le_abs_self _).trans hk) hm.le,
      congrArg (· * (k:ℝ)^δ) h₀]
  refine ⟨n,?_,?_⟩
  · have hh : D ≤ L*(k:ℝ)^δ := (div_le_iff₀' hL).mp hD
    have h : 0 ≤ L*(k:ℝ)^δ/m - D/m :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right hh hm.le)
    have hf' : (n:ℝ) ≤ (L*(k:ℝ)^δ-D)/m := by rw [sub_div]; exact Nat.floor_le h
    linarith [(le_div_iff₀ hm).mp hf']
  · rw [← log_lt_log_iff hc (by positivity),log_pow,log_mul hC.ne' hk''.ne']
    have hn : (L*(k:ℝ)^δ-D)/m < n+1 := by rw [sub_div]; exact Nat.lt_floor_add_one _
    apply lt_of_mul_lt_mul_right _ hm.le
    linarith only [hu,mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).mp hn) h₂,
      show 0 < m*log 2 by positivity]

/-- Threshold selection in (enc-bk), uniform in the tail function. -/
theorem threshold {J η : ℝ} (hJ : 1 ≤ J) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 < C) (hm : 0 < m) (hL : 0 < L) (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ A H : ℝ, 0 < A → L*(k:ℝ)^δ*A ≤ H →
      ∀ p : ℝ → ℝ, Antitone p → p (D*A) ≤ η/J^2 * exp (-1) → exp (-(C*k)) ≤ p H →
        ∃ h, D*A ≤ h ∧ h ≤ H ∧ J^2*p (h-m*A)^2 ≤ η*p h := by
  filter_upwards [enough_steps hC hm hL hδ D] with k hk A H hA hH p hp hs hl
  obtain ⟨n,hn,hn'⟩ := hk
  have h₁ : 1 ≤ J^2 := one_le_pow₀ hJ
  have h₂ := zero_lt_one.trans_le h₁
  have hα : η/J^2 ≤ 1 := (div_le_one h₂).mpr (hη'.trans h₁)
  have hf : D*A + n*(m*A) ≤ H := by linarith only [mul_le_mul_of_nonneg_right hn hA.le,hH]
  obtain ⟨h,ha,hb,he⟩ := squaring hp (by positivity) hα (by positivity) hs hl hf hn'
  rw [div_mul_eq_mul_div] at he
  exact ⟨h,ha,hb,(le_div_iff₀' h₂).mp he⟩

end Band

end Coordinates

end Response

end
end KPZ
