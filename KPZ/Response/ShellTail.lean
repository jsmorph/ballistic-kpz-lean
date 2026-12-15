module

public import KPZ.Response.ShellClosure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open Trials

namespace Shell

def severity (Z : ℝ) (j l : ℕ) := Z*((((j:ℤ)-l).natAbs:ℝ)+1)

theorem severity_ge {Z : ℝ} (hZ : 1 ≤ Z) (j l : ℕ) : 1 ≤ severity Z j l :=
  one_le_mul_of_one_le_of_one_le hZ (by have := Nat.cast_nonneg (α := ℝ) ((j:ℤ)-l).natAbs; linarith)

theorem confidence {C k : ℝ} (hC : 1 ≤ C) (hk : 0 < k) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ (j l m : ℕ), m ≤ ((j:ℤ)-l).natAbs+1 →
      2^m*(2*(2*C*exp (-severity Z j l))) ≤ share ((j:ℤ)-l) / fee k ((j:ℤ)-l) := by
  let A := 4*C*series
  have hA : 0 < A := mul_pos (by linarith) series_pos
  let Z := A+3+2*k
  have hz : 1 ≤ Z := by unfold Z; linarith
  refine ⟨Z,hz,?_⟩
  intro j l m hm
  let d := (((j:ℤ)-l).natAbs:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hm' : (m:ℝ) ≤ d+1 := by unfold d; exact_mod_cast hm
  have h₂ : (2:ℝ)^m ≤ exp m := by
    calc
      _ ≤ exp 1 ^ m := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
      _ = exp m := by rw [← exp_nat_mul,mul_one]
  rw [share,fee,le_div_iff₀ (exp_pos _),le_div_iff₀ series_pos]
  change 2^m*(2*(2*C*exp (-severity Z j l)))*exp (k*(2*d+1))*series ≤ exp (-d)
  rw [show 2^m*(2*(2*C*exp (-severity Z j l)))*exp (k*(2*d+1))*series =
    2^m*A*exp (-severity Z j l)*exp (k*(2*d+1)) by unfold A; ring]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul h₂
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp A))
        hA.le (exp_pos _).le) (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  change (m:ℝ)+A+ -(Z*(d+1))+k*(2*d+1) ≤ -d
  unfold Z
  linarith only [hm',hA,hk,hd,mul_nonneg hA.le hd]

variable {D M : ℕ} {S : Set ℝ} {N : ℝ≥0} {C k ε p Z : ℝ}

theorem tests (g : Grid D M) (N : ℝ≥0) (U : ℕ → ℕ → Set Input)
    (hU : ∀ j l, Depends (region j) (U j l))
    (he : ∀ j l, law.real (U j l)ᶜ ≤ 2*C*exp (-severity Z j l))
    (hz : ∀ (j l m : ℕ), m ≤ ((j:ℤ)-l).natAbs+1 →
      2^m*(2*(2*C*exp (-severity Z j l))) ≤ share ((j:ℤ)-l) / fee k ((j:ℤ)-l)) :
    ∃ E : Fin D → Fin M → Set Points, Events g E ∧ Tail N g E k ∧
      ∀ j i, ∀ p ∈ E j i, p.1.2 ∈ U j.val (g.level i) ∧ p.2.2 ∈ U j.val (g.level i) := by
  choose E hm ho hb hv hu using fun (j : Fin D) (i : Fin M) =>
    g.close_input j i (hU j.val (g.level i)) (he j.val (g.level i)) N
  refine ⟨E,⟨hm,ho,hv⟩,?_,hu⟩
  intro j i
  exact (hb j i).mono fun _ h => h.trans (hz _ _ _ (g.active_card j i))

end Shell

end Coordinates

end Response

end
end KPZ
