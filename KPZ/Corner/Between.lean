module

public import KPZ.Corner.Basic
public import KPZ.Corner.Moving

@[expose] public section

namespace KPZ.Corner

noncomputable section

def shiftEnv (p : Cell) (z : Reference.Environment) : Reference.Environment :=
  fun i j => z (i+p.1+p.2) (j+p.1)

def between (p x : Cell) (z : Reference.Environment) : ℝ :=
  if p ≤ x then passage (x.1-p.1).toNat (x.2-p.2) (shiftEnv p z) else 0

@[fun_prop] theorem continuous_shiftEnv (p : Cell) : Continuous (shiftEnv p) := by
  unfold shiftEnv
  fun_prop

@[fun_prop] theorem continuous_between (p x : Cell) : Continuous (between p x) := by
  unfold between
  split <;> fun_prop

end
end KPZ.Corner
