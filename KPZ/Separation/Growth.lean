module

public import KPZ.Separation.Periods

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
open scoped Classical
noncomputable section

variable {a : PriceScales} {Λ i j : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}

theorem PriceScales.factor_upper (a : PriceScales) : a.f ≤ 1/10 := by
  have hl : 10 ≤ a.K * a.ratio := by
    have hu : 10 ≤ a.ratio := by linarith [a.ratio_lower,a.large]
    exact hu.trans (le_mul_of_one_le_left a.ratio_pos.le (by linarith [a.large]))
  have hh : a.K * a.ratio * a.f ≤ 1 := a.increase
  linarith [mul_le_mul_of_nonneg_right hl a.factor.le]

theorem normalized_width (h : Widths Λ a.f w) (i : ℕ) :
    exp (log 2 * (if Sharp a.δ w i then 1 else 0)) * (w (i+1)/a.rate i) ≤
      w (i+2)/a.rate (i+1) := by
  classical
  rw [← mul_div_assoc,div_le_div_iff₀ (a.rate_pos _) (a.rate_pos _),a.rate_succ]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (a.rate_pos i).le
  split
  next hs =>
    rw [mul_one,exp_log (by norm_num)]
    have hl := mul_le_mul_of_nonneg_left hs.2 a.factor.le
    have hu : 2*((1+a.δ)*a.f) ≤ 1 := by
      have hd := mul_le_mul_of_nonneg_right a.spacing.small a.factor.le
      linarith [a.factor_upper]
    linarith [mul_le_mul_of_nonneg_right hu (h.pos (i+2)).le]
  rw [mul_zero,exp_zero,one_mul,mul_comm]
  exact h.ratio _

theorem width_growth (h : Widths Λ a.f w) (hij : i ≤ j) :
    exp (log 2 * (count (Sharp a.δ w) j - count (Sharp a.δ w) i)) *
      (w (i+1)/a.rate i) ≤ w (j+1)/a.rate j := by
  classical
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    apply le_trans _ (normalized_width h j)
    rw [count_succ,add_sub_right_comm,add_comm (_ - _),mul_add,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

def duration (T : ℕ) := log (4*((T:ℝ)+1))/log 2

theorem duration_nonneg (T : ℕ) : 0 ≤ duration T :=
  div_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T]))
    (log_nonneg (by norm_num))

theorem LeastPrices.narrower (h : LeastPrices a Λ w N X) (hij : i ≤ j) :
    X j ≤ 2*X i := by
  have h₁ := ((h.valid i).band.fits h.toWidths a.spacing).1
  have h₂ := ((h.valid j).band.fits h.toWidths a.spacing).2
  linarith [h.anti (Nat.succ_le_succ hij),h.pos (i+1)]

theorem LeastPrices.growth (h : LeastPrices a Λ w N X) {T : ℕ} (hij : i ≤ j)
    (hs : duration T ≤ count (Sharp a.δ w) j - count (Sharp a.δ w) i) :
    2*T * (X i / a.rate i) ≤ X j / a.rate j := by
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  rw [duration,div_le_iff₀ hlog,mul_comm (_ - _),log_le_iff_le_exp (by positivity)] at hs
  have h₁ := ((h.valid i).band.fits h.toWidths a.spacing).2
  have h₂ := ((h.valid j).band.fits h.toWidths a.spacing).1
  have hw := width_growth h.toWidths hij
  have h₃ := (mul_le_mul_of_nonneg_right hs
    (div_pos (h.pos (i+1)) (a.rate_pos i)).le).trans hw
  have h₄ := div_le_div_of_nonneg_right h₂ (a.rate_pos j).le
  rw [mul_div_assoc] at h₄
  have h₅ := div_le_div_of_nonneg_right h₁ (a.rate_pos i).le
  have hp := div_pos (h.valid i).admissible.positive (a.rate_pos i)
  have he := mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α := ℝ) T)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hp.le]


theorem LeastPrices.group (h : LeastPrices a Λ w N X) (i : ℕ) {R : ℝ}
    (hr : budget a N i ≤ R) :
    ∃ n : ℕ, Admissible a.M n (X i) ∧ price Λ a.s n (X i) ≤ a.rate i * n ∧
      R ≤ a.rate i * n ∧ a.rate i * n ≤ 2*R := by
  have hb := h.positive i
  have hp := hb.trans_le hr
  let k := ⌈R / budget a N i⌉₊
  have h₁ : R ≤ (k:ℝ)*budget a N i := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have h₂ : (k:ℝ)*budget a N i ≤ 2*R := by
    apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos hp hb).le).le hb.le).trans
    rw [add_mul,div_mul_cancel₀ _ hb.ne',one_mul]
    linarith
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos hp hb)
  have he : a.rate i * (↑(k*N i):ℝ) = k * budget a N i := by
    rw [Nat.cast_mul,budget,mul_left_comm]
  have hv := h.valid i
  refine ⟨k*N i,hv.admissible.mul hk,?_,by rwa [he],by rwa [he]⟩
  rw [he]
  exact (price_group h.penalty a.params hv.admissible (a.group.trans (hv.size h.toWidths))
    hk).trans (mul_le_mul_of_nonneg_left hv.bound (Nat.cast_nonneg _))

theorem LeastPrices.later (h : LeastPrices a Λ w N X) {n m T : ℕ} (hij : i ≤ j)
    (hs : duration T ≤ count (Sharp a.δ w) j - count (Sharp a.δ w) i)
    (he : a.rate i * n ≤ a.rate j * m) :
    T*(n:ℝ) ≤ m ∧ T*(n*X i) ≤ m*X j := by
  have hr := h.growth hij hs
  have hi := (h.valid i).admissible.positive
  have hj := (h.valid j).admissible.positive
  have h₁ := mul_le_mul hr he (by have := a.rate_pos i; positivity)
    (div_pos hj (a.rate_pos j)).le
  rw [mul_assoc (2*(T:ℝ)),← mul_assoc (X i / a.rate i),
    div_mul_cancel₀ _ (a.rate_pos _).ne',← mul_assoc (X j / a.rate j),
    div_mul_cancel₀ _ (a.rate_pos _).ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h.narrower hij) (Nat.cast_nonneg (α := ℝ) m)
  constructor
  · apply le_of_mul_le_mul_right _ hi
    linarith
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hi.le)]

end
end KPZ.Separation
