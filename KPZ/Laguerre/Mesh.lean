module

public import KPZ.Laguerre.Basic
public import KPZ.Triangle.Reduction

@[expose] public section

namespace KPZ.Laguerre

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

def c (m : ℕ) := cubeScale (4*m)

def delta (m : ℕ) := 2 / c m

def scaled (m : ℕ) (s x y : ℝ) : ℝ :=
  if ⌊x / delta m⌋₊ < m ∧ ⌊y / delta m⌋₊ < m then
    entry (Triangle.threshold m s) (m-1-⌊x / delta m⌋₊) (m-1-⌊y / delta m⌋₊) / delta m
  else 0

theorem c_pos (hm : 0 < m) : 0 < c m := cubeScale_pos (by positivity)

theorem delta_pos (hm : 0 < m) : 0 < delta m := div_pos zero_lt_two (c_pos hm)

end
end KPZ.Laguerre
