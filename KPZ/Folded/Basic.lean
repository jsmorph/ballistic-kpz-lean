module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace KPZ.Folded

abbrev State (W : ℕ) := Fin W → ℕ

def initial (W D : ℕ) [NeZero W] : State W :=
  fun j => if j = 0 then 0 else D+1

variable {W : ℕ} [NeZero W]

def gain (d : State W) (i : Fin W) : ℕ := if d i = 0 then 1 else 0

def update (D : ℕ) (d : State W) (i j : Fin W) : ℕ :=
  if D < d i then d j
  else if j = i then d i + gain d i - 1
  else min (D+1) ((if j = i+1 ∨ i = j+1 then min (d j) (d i) else d j) + gain d i)

structure Drift (W D Q L : ℕ) [NeZero W] where
  valid : State W → Prop
  start : valid (initial W D)
  closed : ∀ d, valid d → ∀ i, valid (update D d i)
  V : State W → ℕ
  cap : ℕ
  bounded : ∀ d, valid d → V d ≤ cap
  drift : ∀ d, valid d → L + W * V d ≤ Q * (∑ i, gain d i) + ∑ i, V (update D d i)

end KPZ.Folded
