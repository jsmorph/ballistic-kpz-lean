module

public import KPZ.Narrow.Mean

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

open Savings

variable {ε : ℝ}

theorem dimensions (P ρ : ℕ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ Lower.highMean P * span (k*k) ≤ (k:ℝ)^16 ∧
      4*(1+8*toll P*k)*ρ ≤ ε*((k:ℝ)*k) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (32*Lower.highMean P)
    (max 1 (4*(1+8*toll P)*ρ/ε)))
  obtain ⟨h₁,h'⟩ := max_lt_iff.mp hk
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h'
  have hp := (div_lt_iff₀' hε).mp h₃
  have h : 0 < (k:ℝ) := zero_lt_one.trans h₂
  refine ⟨k,by exact_mod_cast h,?_,?_⟩
  · calc
      _ = 32*Lower.highMean P * (k:ℝ)^4 := by simp only [span,Nat.cast_mul]; push_cast; ring
      _ ≤ k * (k:ℝ)^4 := mul_le_mul_of_nonneg_right h₁.le (by positivity)
      _ = (k:ℝ)^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h₂.le (by decide)
  calc
    _ ≤ 4*(k+8*toll P*k)*ρ := by gcongr
    _ = 4*(1+8*toll P)*ρ*k := by ring
    _ ≤ ε*k*k := mul_le_mul_of_nonneg_right hp.le h.le
    _ = _ := mul_assoc _ _ _

theorem budget_le {k : ℕ} (hm : g.m = k*k)
    (hk : 4*(1+8*toll P*k)*g.ρ ≤ ε*((k:ℝ)*k)) :
    4*g.budget P k ≤ ε*g.q := by
  rw [budget,a,q,hm]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) g.r)]

theorem linear (hε : 0 < ε) (hb : 4*g.budget P K ≤ ε*g.q)
    (hc : 4*collisionRate g.q (savingBound J P T) ≤ ε*A)
    (hA : 0 < A) (n : ℕ) :
    g.budget P K * (g.count n + 1:ℝ) +
        collisionRate g.q (savingBound J P T) * ((2*n:ℕ)+1:ℝ) / A ≤
      ε*n+(2*g.budget P K+ε) := by
  have hh : (g.q:ℝ)*↑(n/g.q) ≤ n := by exact_mod_cast Nat.mul_div_le n g.q
  have hd := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (n/g.q))
  have hu : collisionRate g.q (savingBound J P T) / A ≤ ε/4 :=
    (div_le_iff₀ hA).mpr (by linarith only [hc])
  unfold count
  push_cast
  rw [show ∀ x y : ℝ, x*y/A = x/A*y from fun x y => by ring]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*(n:ℝ)+1 by positivity),
    hd,mul_le_mul_of_nonneg_left hh hε.le,hε]

end Grid

end
end KPZ.Narrow
