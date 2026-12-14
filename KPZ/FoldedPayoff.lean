module

public import KPZ.Folded.Basic
public import KPZ.Concatenation
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal ENNReal Fin.CommRing
noncomputable section

namespace Folded

variable {W : ℕ} [NeZero W]

def Representatives (X : Fin W → ℤ) : Prop := ∀ i, (X i : Fin W) = i

theorem Representatives.injective {X : Fin W → ℤ} (h : Representatives X) :
    Function.Injective X := by
  intro i j e
  exact (h i).symm.trans ((congrArg (fun n : ℤ => (n : Fin W)) e).trans (h j))

def nextSite (d : State W) (X : Fin W → ℤ) (i j : Fin W) : ℤ :=
  if d i < d j then
    if j = i+1 then X i + 1 else if i = j+1 then X i - 1 else X j
  else X j

theorem Representatives.next {X : Fin W → ℤ} (h : Representatives X) (d : State W) (i : Fin W) :
    Representatives (nextSite d X i) := by
  intro j
  unfold nextSite
  split
  · split
    next he => rw [Int.cast_add,Int.cast_one,h,he]
    split
    next he => rw [Int.cast_sub,Int.cast_one,h,he,add_sub_cancel_right]
    exact h j
  exact h j

def value (D : ℕ) (d : State W) (X : Fin W → ℤ) (ω : Slice) (i : Fin W) : ℕ :=
  if d i ≤ D then seed (X i) ω - d i else 0

def payoff (D : ℕ) (d : State W) (X : Fin W → ℤ) (ω : Slice) : ℕ :=
  ⨆ i, value D d X ω i

variable {D : ℕ} {d : State W} {X : Fin W → ℤ} {ω : Slice} {i : Fin W}

omit [NeZero W] in
theorem le_payoff (h : d i ≤ D) : seed (X i) ω - d i ≤ payoff D d X ω := by
  have he := le_ciSup (Finite.bddAbove_range (value D d X ω)) i
  rw [value,ite_eq_left h] at he
  exact he

theorem payoff_le {m : ℕ} (h : ∀ i, d i ≤ D → seed (X i) ω - d i ≤ m) :
    payoff D d X ω ≤ m := by
  apply ciSup_le
  intro j
  unfold value
  split
  next he => exact h j he
  exact Nat.zero_le _

theorem payoff_initial (W D : ℕ) [NeZero W] (ω : Slice) :
    payoff D (initial W D) (fun i => i.val) ω = seed 0 ω := by
  apply le_antisymm
  · apply payoff_le
    intro i h
    by_cases he : i = 0
    · simp [he,initial]
    simp [initial,he] at h
  simpa [initial] using le_payoff (X := fun i : Fin W => (i.val : ℤ)) (ω := ω)
    (i := 0) (d := initial W D) (D := D) (by simp [initial])

omit [NeZero W] in
@[fun_prop] theorem measurable_payoff (D : ℕ) (d : State W) (X : Fin W → ℤ) :
    Measurable (payoff D d X) := by
  apply Measurable.iSup
  intro i
  by_cases h : d i ≤ D
  · simp only [value,ite_eq_left h]
    exact (measurable_seed _).sub measurable_const
  simp only [value,ite_eq_right h]
  exact measurable_const

theorem payoff_integrable (D : ℕ) (d : State W) (X : Fin W → ℤ) (t : ℝ≥0) :
    Integrable (fun ω => (payoff D d X ω : ℝ)) (clocks t) := by
  have h := integrable_finsetSum Finset.univ (fun i _ => seed_integrable t (X i))
  apply h.mono' (by fun_prop)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hm : payoff D d X ω ≤ ∑ i, seed (X i) ω := by
    apply payoff_le
    intro i _
    exact (Nat.sub_le _ _).trans (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => seed (X j) ω) (Finset.mem_univ i))
  exact_mod_cast hm

end Folded
end
end KPZ
