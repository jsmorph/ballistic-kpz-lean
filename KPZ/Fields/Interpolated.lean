module

public import KPZ.Fields.Scales

@[expose] public section

namespace KPZ.Fields.Contact

open Filter Real Calibration
open scoped NNReal
noncomputable section

variable {α K a b : ℝ} {i n : ℕ}

def scale (α : ℝ) (n : ℕ) : ℝ :=
  let i := Nat.log 2 n
  let θ := log n / log 2 - i
  exp ((1-θ)*log (amplitude α i) + θ*log (amplitude α (i+1)))

def spanScale (α : ℝ) (n : ℕ) := n * width (scale α n / n)

theorem scale_pos (α : ℝ) (n : ℕ) : 0 < scale α n := exp_pos _

theorem scale_dyadic (α : ℝ) (i : ℕ) : scale α (2^i) = amplitude α i := by
  unfold scale
  simp only [Nat.log_pow (show 1 < 2 by norm_num), Nat.cast_pow, Nat.cast_ofNat, log_pow,
    mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne', sub_self, sub_zero,
    one_mul, zero_mul, add_zero]
  exact exp_log (amplitude_pos _ _)

theorem scale_bounds (hα : 0 ≤ α) (hn : 0 < n) :
    amplitude α (Nat.log 2 n) ≤ scale α n ∧ scale α n ≤ amplitude α (Nat.log 2 n + 1) := by
  let j := Nat.log 2 n
  have h₀ : (2:ℝ)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h₁ : (n:ℝ) ≤ 2^(j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have hl := log_le_log (by positivity) h₀
  have hu := log_le_log (by positivity) h₁
  rw [log_pow] at hl hu
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  let θ := log n / log 2 - j
  have ht : 0 ≤ θ := sub_nonneg.mpr ((le_div_iff₀ hp).mpr hl)
  have ht' : θ ≤ 1 := by
    have hu' := (div_le_iff₀ hp).mpr hu
    push_cast at hu'
    unfold θ
    linarith only [hu']
  have hm := log_le_log (amplitude_pos _ _) (amplitude_mono hα (Nat.le_succ j))
  change amplitude α j ≤ exp ((1-θ)*log (amplitude α j)+θ*log (amplitude α (j+1))) ∧
    exp ((1-θ)*log (amplitude α j)+θ*log (amplitude α (j+1))) ≤ amplitude α (j+1)
  rw [← log_le_iff_le_exp (amplitude_pos _ _), ← le_log_iff_exp_le (amplitude_pos _ _)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hm ht]
  · linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht')]

theorem comparable_scale (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hd : ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i)) :
    ∀ᶠ n : ℕ in atTop, beta n ≤ 2*scale α n ∧ scale α n ≤ 2*K*beta n := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop (2^L)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let j := Nat.log 2 n
  have hj : L ≤ j := (Nat.log_pow (by norm_num : 1 < 2) L).ge.trans (Nat.log_mono_right hn)
  have hl : (2:ℝ≥0)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne'
  have hu : (n:ℝ≥0) ≤ 2^(j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  obtain ⟨h₀,h₁⟩ := scale_bounds hα hn'
  refine ⟨(beta_mono (by exact_mod_cast hn') hu).trans ((beta_le_amplitude α (j+1)).trans
    ((slow_growth hα' j).trans (by gcongr))), h₁.trans ((slow_growth hα' j).trans ?_)⟩
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((amplitude_pos _ _).le.trans (hL j hj))
    (beta_pos _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hL j hj).trans
    (mul_le_mul_of_nonneg_left (beta_mono (by positivity) hl) hK)) (by norm_num)

theorem compare_width (ha : 0 < a) (hb : 0 < b) (hK : 1 ≤ K) (h : a ≤ K*b) :
    width a ≤ K*width b := by
  rcases le_total a b with hm | hm
  · exact (width_mono ha.le hb.le hm).trans (le_mul_of_one_le_left (width_pos hb).le hK)
  apply le_of_mul_le_mul_right _ hb
  apply ((div_le_div_iff₀ ha hb).mp (width_ratio hb hm)).trans
  exact (mul_le_mul_of_nonneg_left h (width_pos hb).le).trans_eq (by ring)

theorem span_le (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hK : 1 ≤ K) (h : a ≤ K*b) :
    n * width (a/n) ≤ K * (n * width (b/n)) := by
  rw [mul_left_comm K]
  refine mul_le_mul_of_nonneg_left (compare_width (by positivity) (by positivity) hK ?_)
    (Nat.cast_nonneg _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem dyadic_maximum (α : ℝ) (i : ℕ) :
    IsGreatest {y | ∃ j ≤ i, y = ((2:ℝ)^i / 2^j)^α * beta (2^j)} (scale α (2^i)) := by
  rw [scale_dyadic]
  have he (j : ℕ) (hj : j ≤ i) : ((2:ℝ)^i / 2^j)^α = ((2:ℝ)^α)^(i-j) := by
    rw [div_eq_mul_inv, ← pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hj,
      ← rpow_natCast_mul (by norm_num), mul_comm _ α, rpow_mul_natCast (by norm_num)]
  constructor
  · suffices ∃ j ≤ i, amplitude α i = ((2:ℝ)^α)^(i-j) * beta (2^j) by
      obtain ⟨j,hj,h⟩ := this
      exact ⟨j,hj,by rw [he j hj,h]⟩
    clear he
    induction i with
    | zero => exact ⟨0,le_rfl,by simp [amplitude]⟩
    | succ i ih =>
      rw [amplitude]
      rcases le_total ((2:ℝ)^α * amplitude α i) (beta (2^(i+1))) with h|h
      · exact ⟨i+1,le_rfl,by simp [h]⟩
      obtain ⟨j,hj,he⟩ := ih
      exact ⟨j,by omega,by rw [max_eq_left h,he,show i+1-j = i-j+1 by omega,pow_succ',mul_assoc]⟩
  · rintro _ ⟨j,hj,rfl⟩
    rw [he j hj]
    exact (mul_le_mul_of_nonneg_left (beta_le_amplitude _ _) (by positivity)).trans
      ((growth α j (i-j)).trans_eq (by rw [Nat.add_sub_of_le hj]))

end
end KPZ.Fields.Contact
