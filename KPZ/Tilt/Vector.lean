module

public import KPZ.Tilt.Check
import KPZ.Tilt.Generate
import Mathlib.Tactic.FinCases

namespace KPZ.Tilt

open Check Generate FiniteCheck

set_option maxHeartbeats 12000000 in
private noncomputable def data : ℕ × ℕ := tiltTable 100 5329

private noncomputable def code (k : ℕ) := (data.1 >>> (138*k)) % 2097152
private noncomputable def edges (k j : ℕ) := (data.1 >>> (138*k + 21 + 13*j)) % 8192
private noncomputable def b (k : ℕ) := (data.2 >>> (832*k)) % (2^832)

set_option maxHeartbeats 60000000 in
public theorem tilt_bound : Nonempty Bound := by
  apply checked (N := 5329) (by decide) code b edges (by decide +kernel)
  apply blocks (B := 96) (M := 56) (by decide) (by decide)
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Tilt
