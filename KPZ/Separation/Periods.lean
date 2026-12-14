module

public import KPZ.Separation.Least
public import KPZ.Separation.Sharp

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

structure PeriodPair where
  Λ : ℕ
  n : ℕ
  w : ℝ
  n' : ℕ
  w' : ℝ
  target : ℝ
  β : ℝ

structure ComparisonBounds where
  U : ℝ
  c : ℝ
  C : ℝ
  lo : ℝ
  hi : ℝ
  D : ℝ
  expansion : 1 ≤ U
  positive : 0 < c
  factor : 0 < C
  lower : 0 < lo
  upper : hi < 1
  allowance : 0 ≤ D

structure Comparable (s : ℝ) (M Λ₀ : ℕ) (B : ComparisonBounds) (p : PeriodPair) : Prop where
  penalty : Λ₀ ≤ p.Λ
  early : Admissible M p.n p.w
  late : Admissible M p.n' p.w'
  positive : 0 < p.β
  first : price p.Λ s p.n p.w ≤ p.β
  expanded : B.U * p.w ≤ 1
  deficit : B.c * p.β ≤ p.n * Penalty.deficit p.Λ (B.U*p.w)
  second : price p.Λ s p.n' p.w' ≤ B.C*p.β
  narrower : p.w' ≤ B.C * p.w
  lower : B.lo * p.w ≤ p.target
  upper : p.target ≤ B.hi * p.w
  target : p.n * Penalty.deficit p.Λ ((1-s)/(1+s)*p.target) ≤ B.D*p.β

def Recovered (s : ℝ) (M : ℕ) (D ε : ℝ) (p : PeriodPair) (m : ℕ) : Prop :=
  ∃ y, Admissible M (m*p.n) y ∧ |y/p.target-1| ≤ ε ∧
    price p.Λ s (m*p.n) y ≤ (1+s)*m*p.β*(D+ε)

/-- Proposition 8.4, with a fixed multiplier on an unbounded set of indices. -/
def TwoPeriods (s : ℝ) (M Λ₀ : ℕ) : Prop :=
  ∀ B : ComparisonBounds, ∀ p : ℕ → PeriodPair,
    (∀ k, Comparable s M Λ₀ B (p k)) →
    Tendsto (fun k => (p k).n * (p k).w) atTop atTop →
    Tendsto (fun k => ((p k).n':ℝ) / (p k).n) atTop atTop →
    Tendsto (fun k => ((p k).n' * (p k).w') / ((p k).n * (p k).w)) atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∃ᶠ k : ℕ in atTop, Recovered s M B.D ε (p k) m

theorem TwoPeriods.uniform {s : ℝ} {M Λ₀ : ℕ} (h : TwoPeriods s M Λ₀)
    (B : ComparisonBounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ p : PeriodPair, Comparable s M Λ₀ B p →
      T ≤ p.n*p.w → T*p.n ≤ (p.n':ℝ) → T*(p.n*p.w) ≤ p.n'*p.w' →
      ∃ m : ℕ, 0 < m ∧ m ≤ T ∧ Recovered s M B.D ε p m := by
  by_contra! hn
  choose p hp ht hl hw hb using hn
  have hn (k) : (0:ℝ) < (p k).n := Nat.cast_pos.mpr (hp k).early.length
  have h₁ := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have h₂ := tendsto_atTop_mono (fun k => (le_div_iff₀ (hn k)).mpr (hl k))
    tendsto_natCast_atTop_atTop
  have h₃ := tendsto_atTop_mono (fun k =>
    (le_div_iff₀ (mul_pos (hn k) (hp k).early.positive)).mpr (hw k))
    tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hf⟩ := h B p hp h₁ h₂ h₃ ε hε
  obtain ⟨k,hk,hg⟩ := frequently_atTop.mp hf m
  exact hb k m hm hk hg

end
end KPZ.Separation
