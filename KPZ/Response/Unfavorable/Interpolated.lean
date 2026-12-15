module

public import KPZ.Fields.Interpolated

@[expose] public section

namespace KPZ.Fields.Contact

open Filter Real Calibration
open scoped NNReal
noncomputable section

variable {t : ℝ≥0} {α K : ℝ}

/-- The log-linear interpolation in (cr-env) for arbitrary real durations. -/
def realScale (α : ℝ) (t : ℝ≥0) : ℝ :=
  let i := Nat.log 2 ⌊(t:ℝ)⌋₊
  let θ := log (t:ℝ) / log 2 - i
  exp ((1-θ)*log (amplitude α i) + θ*log (amplitude α (i+1)))

def realSpan (α : ℝ) (t : ℝ≥0) : ℝ := t * width (realScale α t / t)

theorem realScale_nat (α : ℝ) (n : ℕ) : realScale α n = scale α n := by
  simp [realScale,scale]

theorem realScale_dyadic (α : ℝ) (i : ℕ) :
    IsGreatest {y | ∃ j ≤ i, y = ((2:ℝ)^i / 2^j)^α * beta (2^j)}
      (realScale α (2^i)) := by
  rw [← show ((2^i:ℕ):ℝ≥0) = 2^i by simp,realScale_nat]
  exact dyadic_maximum α i

theorem realScale_pos (α : ℝ) (t : ℝ≥0) : 0 < realScale α t := exp_pos _

theorem bracket_scale (hα : 0 ≤ α) (ht : 1 ≤ t) :
    let j := Nat.log 2 ⌊(t:ℝ)⌋₊
    (2:ℝ≥0)^j ≤ t ∧ t ≤ 2^(j+1) ∧
    amplitude α j ≤ realScale α t ∧ realScale α t ≤ amplitude α (j+1) := by
  let n := ⌊(t:ℝ)⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht)
  let j := Nat.log 2 n
  have h₀ : (2:ℝ)^j ≤ t := (show (2:ℝ)^j ≤ n by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)).trans (Nat.floor_le t.coe_nonneg)
  have h₁ : (t:ℝ) ≤ 2^(j+1) := by
    apply (Nat.lt_floor_add_one (t:ℝ)).le.trans
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  refine ⟨by exact_mod_cast h₀,by exact_mod_cast h₁,?_⟩
  have hl := log_le_log (by positivity) h₀
  have hu := log_le_log (NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)) h₁
  rw [log_pow] at hl hu
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  let θ := log (t:ℝ) / log 2 - j
  have ht₀ : 0 ≤ θ := sub_nonneg.mpr ((le_div_iff₀ hp).mpr hl)
  have ht₁ : θ ≤ 1 := by
    have hh := (div_le_iff₀ hp).mpr hu
    push_cast at hh
    unfold θ
    linarith only [hh]
  have hm := log_le_log (amplitude_pos _ _) (amplitude_mono hα (Nat.le_succ j))
  change amplitude α j ≤ exp ((1-θ)*log (amplitude α j)+θ*log (amplitude α (j+1))) ∧
    exp ((1-θ)*log (amplitude α j)+θ*log (amplitude α (j+1))) ≤ amplitude α (j+1)
  rw [← log_le_iff_le_exp (amplitude_pos _ _),← le_log_iff_exp_le (amplitude_pos _ _)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hm ht₀]
  · linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht₁)]

private theorem compare_span (ht : 0 < t) (hK : 1 ≤ K) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : a ≤ K*b) :
    (t:ℝ)*width (a/t) ≤ K*(t*width (b/t)) := by
  have ht' := NNReal.coe_pos.mpr ht
  rw [mul_left_comm K]
  refine mul_le_mul_of_nonneg_left (compare_width (by positivity) (by positivity) hK ?_)
    t.coe_nonneg
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h t.coe_nonneg

theorem comparable_at (hα : 0 ≤ α) (hα' : α ≤ 1) (hK : 1 ≤ K)
    {t : ℝ≥0} (ht₀ : 1 ≤ t) (hd : let j := Nat.log 2 ⌊(t:ℝ)⌋₊
      amplitude α j ≤ K*beta (2^j)) :
    beta t ≤ 2*realScale α t ∧ realScale α t ≤ 2*K*beta t ∧
      spatialWidth t ≤ 2*realSpan α t ∧ realSpan α t ≤ 2*K*spatialWidth t := by
  let j := Nat.log 2 ⌊(t:ℝ)⌋₊
  obtain ⟨hl,hu,h₀,h₁⟩ := bracket_scale hα ht₀
  have hh := zero_lt_one.trans_le ht₀
  have hb : beta t ≤ 2*realScale α t := (beta_mono hh hu).trans
    ((beta_le_amplitude α (j+1)).trans ((slow_growth hα' j).trans (by gcongr)))
  have ha : realScale α t ≤ 2*K*beta t := by
    apply h₁.trans ((slow_growth hα' j).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd.trans
      (mul_le_mul_of_nonneg_left (beta_mono (by positivity) hl) (zero_le_one.trans hK)))
      (by norm_num)
  exact ⟨hb,ha,compare_span hh (by norm_num) (beta_pos _) (realScale_pos _ _) hb,
    compare_span hh (by linarith) (realScale_pos _ _) (beta_pos _) ha⟩

theorem comparable_real (hα : 0 ≤ α) (hα' : α ≤ 1) (hK : 1 ≤ K)
    (hd : ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i)) :
    ∀ᶠ t : ℝ≥0 in atTop, beta t ≤ 2*realScale α t ∧ realScale α t ≤ 2*K*beta t ∧
      spatialWidth t ≤ 2*realSpan α t ∧ realSpan α t ≤ 2*K*spatialWidth t := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop ((2:ℝ≥0)^L),eventually_ge_atTop 1] with t ht ht₀
  let j := Nat.log 2 ⌊(t:ℝ)⌋₊
  have hj : L ≤ j := (Nat.log_pow (by norm_num : 1 < 2) L).ge.trans
    (Nat.log_mono_right (Nat.le_floor (by exact_mod_cast ht)))
  exact comparable_at hα hα' hK ht₀ (hL j hj)

end
end KPZ.Fields.Contact
