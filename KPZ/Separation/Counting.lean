module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KPZ.Separation

open Real
open scoped Classical
noncomputable section

def count (S : ℕ → Prop) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, if S i then (1:ℝ) else 0

def exceptions (S : ℕ → Prop) (k : ℕ) := (k:ℝ) - count S k

@[simp] theorem count_zero (S : ℕ → Prop) : count S 0 = 0 := by simp [count]
@[simp] theorem exceptions_zero (S : ℕ → Prop) : exceptions S 0 = 0 := by simp [exceptions]

theorem count_succ (S : ℕ → Prop) (i : ℕ) :
    count S (i+1) = count S i + if S i then 1 else 0 := by
  rw [count,Finset.sum_range_succ]; rfl

theorem exceptions_mono (S : ℕ → Prop) : Monotone (exceptions S) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [exceptions,exceptions,count_succ,Nat.cast_add,Nat.cast_one]
  split <;> linarith

structure PriceControl (S : ℕ → Prop) (β : ℕ → ℝ) (b C D : ℝ) : Prop where
  positive : 0 < b
  factor : 1 ≤ C
  threshold : 0 ≤ D
  floor : ∀ i, b ≤ β i
  drop : ∀ i, S i → β (i+1) ≤ β i / 2
  jump : ∀ i j, ¬ S i → i < j → D ≤ count S j - count S i →
    β (i+1) ≤ C * max (β i) (β j)

variable {S : ℕ → Prop} {β : ℕ → ℝ} {b C D : ℝ}

def balance (S : ℕ → Prop) (C D : ℝ) (k : ℕ) :=
  log 2 * count S k - (D * log 2 + log C) * exceptions S k

theorem balance_sharp {i : ℕ} (h : S i) :
    balance S C D (i+1) = balance S C D i + log 2 := by
  simp only [balance,exceptions,count_succ,ite_eq_left h,Nat.cast_add,Nat.cast_one]
  ring

theorem balance_exception {i : ℕ} (h : ¬S i) :
    balance S C D (i+1) = balance S C D i - (D * log 2 + log C) := by
  simp only [balance,exceptions,count_succ,ite_eq_right h,Nat.cast_add,Nat.cast_one]
  ring

namespace PriceControl

theorem pos (h : PriceControl S β b C D) (i : ℕ) : 0 < β i :=
  h.positive.trans_le (h.floor i)

theorem ordinary (h : PriceControl S β b C D) {i j : ℕ} (hij : i ≤ j)
    (hsmall : ∀ k, i ≤ k → k < j → β (k+1) ≤ C * β k) :
    balance S C D j + log (β j) ≤ balance S C D i + log (β i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    apply le_trans _ (ih fun k hk hk' => hsmall k hk (by omega))
    by_cases hj : S j
    · have hl := log_le_log (h.pos _) (h.drop j hj)
      rw [log_div (h.pos _).ne' (by norm_num)] at hl
      rw [balance_sharp hj]
      linarith
    have hl := log_le_log (h.pos _) (hsmall j hij (by omega))
    rw [log_mul (zero_lt_one.trans_le h.factor).ne' (h.pos _).ne'] at hl
    rw [balance_exception hj]
    linarith [mul_nonneg h.threshold (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem count_interval (h : PriceControl S β b C D) {a j : ℕ} {K : ℝ} (ha : a ≤ j)
    (hl : ∀ k, a ≤ k → k ≤ j →
      log (β a) - log (β k) ≤ K ∨ ((k:ℝ) - a) * log 2 ≤ K) :
    balance S C D j ≤ balance S C D a + K := by
  have hc := log_nonneg h.factor
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hd := mul_nonneg h.threshold h₂.le
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let J := (Finset.Ico a j).filter fun i => C * β i < β (i+1)
    by_cases hJ : J.Nonempty
    · let i := J.max' hJ
      obtain ⟨hi,hg⟩ := Finset.mem_filter.mp (show i ∈ J from J.max'_mem hJ)
      obtain ⟨hai,hij⟩ := Finset.mem_Ico.mp hi
      have he : ¬S i := fun hs => hg.not_ge ((h.drop i hs).trans
        (by linarith [h.pos i,mul_le_mul_of_nonneg_right h.factor (h.pos i).le]))
      have hbal := balance_exception (C := C) (D := D) he
      have hprev := ih i hij hai fun k hk hk' => hl k hk (hk'.trans hij.le)
      by_cases hmany : D ≤ count S j - count S i
      · have hx := h.jump i j he hij hmany
        have hl : β (i+1) ≤ C * β j := by
          rcases max_choice (β i) (β j) with e|e <;> rw [e] at hx
          · exact False.elim (hg.not_ge hx)
          exact hx
        have hn := log_le_log (h.pos _) hl
        rw [log_mul (zero_lt_one.trans_le h.factor).ne' (h.pos _).ne'] at hn
        have ho := h.ordinary (show i+1 ≤ j from hij) (by
          intro k hk hk'
          by_contra! hlarge
          have hm : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hk'⟩,hlarge⟩
          exact (Nat.not_le_of_lt hk) (J.le_max' _ hm))
        linarith
      have hm := mul_le_mul_of_nonneg_left (exceptions_mono S (show i+1 ≤ j from hij))
        (add_nonneg hd hc)
      have hcount : count S (i+1) = count S i := by simp [count_succ,he]
      have hn := mul_le_mul_of_nonneg_left (lt_of_not_ge hmany).le h₂.le
      unfold balance at *
      rw [hcount] at hbal
      linarith
    rcases hl j ha le_rfl with hfloor|hshort
    · have ho := h.ordinary ha (by
        intro k hk hk'
        exact le_of_not_gt fun hg =>
          hJ ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk,hk'⟩,hg⟩⟩)
      linarith
    have he := mul_le_mul_of_nonneg_left (exceptions_mono S ha)
      (add_nonneg h₂.le (add_nonneg hd hc))
    unfold balance exceptions at *
    linarith only [he,hshort]

theorem count_bound (h : PriceControl S β b C D) (j : ℕ) :
    balance S C D j ≤ log (β 0) - log b := by
  have hl (k : ℕ) := sub_le_sub_left (log_le_log h.positive (h.floor k)) (log (β 0))
  simpa only [show balance S C D 0 = 0 by simp [balance],zero_add] using
    h.count_interval (Nat.zero_le j) (fun k _ _ => Or.inl (hl k))

end PriceControl

end
end KPZ.Separation
