module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace KPZ.Tilt

abbrev State := ℤ → ℤ

def sites : Finset ℤ := {-3,-2,-1,1,2,3}
def initial : State := fun _ => -3
def emit (a : State) : State := fun j => if j ∈ sites then min 3 (a j) else -3

def off (a : State) (i : ℤ) : Option State :=
  if a i = -3 then some a
  else if |i| = 1 ∧ 0 < a i then none
  else some (emit fun j =>
    if j = i then a i + 1
    else if |j-i| = 1 then max (a j) (a i)
    else a j)

def stay (a : State) : State :=
  emit fun j => max (if |j| = 1 then -1 else -3) (a j - 1)

def step (a : State) (d : ℤ) : Option State :=
  if 0 < a d then none
  else some (emit fun j =>
    let i := j + d
    if i = 0 then 2
    else if i = -d then max (a i) (if d < 0 then 1 else 0)
    else a i)

def weight (b : State → ℕ) : Option State → ℕ
  | none => 0
  | some t => b t

structure Bound where
  valid : State → Prop
  start : valid initial
  bounds : ∀ a, valid a → ∀ i, -3 ≤ a i ∧ a i ≤ 3
  outside : ∀ a, valid a → ∀ i ∉ sites, a i = -3
  off_valid : ∀ a, valid a → ∀ i ∈ sites, ∀ t, off a i = some t → valid t
  stay_valid : ∀ a, valid a → valid (stay a)
  step_valid : ∀ a, valid a → ∀ d, |d| = 1 → ∀ t, step a d = some t → valid t
  b : State → ℕ
  positive : ∀ a, valid a → 0 < b a
  bound : ∀ a, valid a →
    1000 * (35 * (∑ i ∈ sites, weight b (off a i)) +
      49 * b (stay a) + 49 * weight b (step a 1) + 25 * weight b (step a (-1))) <
    35 * 7988 * b a

end KPZ.Tilt
