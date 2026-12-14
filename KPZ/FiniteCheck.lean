module

public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace KPZ.FiniteCheck

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem of_every {f : ℕ → Bool} {n : ℕ} (h : every f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact h.1
    · exact ih h.2 i hl

def block (f : ℕ → Bool) (n B j : ℕ) := every (fun i => f (B*j+i)) (min B (n-B*j))

theorem blocks {f : ℕ → Bool} {n B M : ℕ} (hb : 0 < B) (hm : n ≤ B*M)
    (h : ∀ j : Fin M, block f n B j = true) : ∀ k, k < n → f k = true := by
  intro k hk
  have hj : k/B < M := (Nat.div_lt_iff_lt_mul hb).mpr
    (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hk hm)
  have he := Nat.div_add_mod k B
  have hi : k%B < min B (n - B*(k/B)) := Nat.lt_min.mpr ⟨Nat.mod_lt _ hb,by omega⟩
  have hu := of_every (h ⟨_,hj⟩) _ hi
  exact (congrArg f he).symm.trans hu

end KPZ.FiniteCheck
