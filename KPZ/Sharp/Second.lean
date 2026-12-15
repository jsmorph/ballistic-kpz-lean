module

public import KPZ.Sharp.Failure

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels

def NoSaving (c : Setup) (D : ℕ) :=
  ∀ r : Rule (c.f.mul D), c.β/3 ≤ r.mean c.Λ

structure Second (g : Grid) (D m : ℕ) (c d : Setup) : Prop where
  mesh : d.Λ = c.Λ
  frame : d.f = c.f.mul m
  budget : c.β ≤ 8*d.β
  geometry : FrameAt g d
  expensive : NoSaving d D

variable {g : Grid} {D m k j : ℕ}

namespace Failure

variable (b : Failure g)

def grouped (m : ℕ) := price b.Λ g.s (m*b.n) b.w

theorem grouped_le (hm : 0 < m) : b.grouped m ≤ m*b.β :=
  (price_group b.positive g.params b.admissible b.enough hm).trans
    (mul_le_mul_of_nonneg_left b.low (Nat.cast_nonneg _))

theorem drop (hD : 2 ≤ D) (hm : 2 ≤ m) (hk : (↑(D^j*m):ℝ) ≤ b.K)
    (hj : 4*(m:ℝ) < 2^j) :
    ∃ k, m ≤ k ∧ k ≤ D^j*m ∧ b.grouped k/2 < b.grouped (D*k) := by
  have hd : 1 ≤ D := by omega
  have h₀ (i) (hi : i ≤ j) : m ≤ D^i*m ∧ D^i*m ≤ D^j*m :=
    ⟨Nat.le_mul_of_pos_left _ (pow_pos (show 0 < D by omega) _),
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd hi)⟩
  by_contra! h
  have h₁ (i) (hi : i ≤ j) : 2^i*b.grouped (D^i*m) ≤ m*b.β := by
    induction i with
    | zero => simpa using b.grouped_le (show 0 < m by omega)
    | succ i ih =>
      have hu := mul_le_mul_of_nonneg_left (h _ (h₀ i (by omega)).1 (h₀ i (by omega)).2)
        (show (0:ℝ) ≤ 2^i by positivity)
      rw [pow_succ,pow_succ',mul_assoc D]
      linarith only [hu,ih (by omega)]
  have h₂ : b.β/4 < b.grouped (D^j*m) := b.blocked _ (hm.trans (h₀ _ le_rfl).1) hk
  linarith only [h₁ j le_rfl,mul_lt_mul_of_pos_right hj b.budget,
    mul_lt_mul_of_pos_left h₂ (show (0:ℝ) < 2^j by positivity)]

theorem second (hD : 2 ≤ D) (hm : 2 ≤ m) (hk : (m:ℝ) ≤ b.K)
    (hh : b.grouped m/2 < b.grouped (D*m)) : ∃ d, Second g D m b.old d := by
  have hp : 0 < m := by omega
  have h₁ : b.β/4 < b.grouped m := b.blocked m hm hk
  have h₂ : 0 < b.grouped m := by linarith [b.budget]
  have h₃ : 1000000/g.s ≤ (↑(m*b.n):ℝ)*b.w := by
    rw [Nat.cast_mul,mul_assoc]
    exact b.fine.trans (le_mul_of_one_le_left
      (mul_nonneg (Nat.cast_nonneg _) b.admissible.positive.le) (by exact_mod_cast hp))
  obtain ⟨d,hΛ,hf,hβ⟩ := setup_exists b.positive (b.admissible.mul hp) h₃
    (show 0 < 3/2*b.grouped m by positivity)
    (show b.grouped m < 3/2*b.grouped m by linarith)
  refine ⟨d,hΛ.trans b.mesh.symm,by rw [hf,b.frame_eq,frame_mul b.Λ g.params b.admissible hp],
    by rw [b.cost_eq,hβ]; linarith [b.budget],
    frameAt (b.admissible.mul hp) (by rw [hΛ,hf]) h₃,?_⟩
  have hf' : d.f.mul D = frame b.Λ g.s (D*m*b.n) b.w := by
    rw [hf,mul_assoc,frame_mul b.Λ g.params (b.admissible.mul hp) (by omega)]
  intro r
  have hprice : b.grouped (D*m) ≤ r.mean b.Λ := by
    have h' (f : Frame) (he : f = frame b.Λ g.s (D*m*b.n) b.w) (r : Rule f) :
        b.grouped (D*m) ≤ r.mean b.Λ := by
      subst f
      exact price_le b.positive r
    exact h' _ hf' r
  rw [hΛ,hβ]
  linarith

end Failure

end
end KPZ.Sharp
