module

public import KPZ.Folded.Check
import KPZ.Folded.Generate
import Mathlib.Tactic.FinCases

namespace KPZ.Folded

open Check Generate FiniteCheck

set_option maxHeartbeats 5000000 in
private def data : ℕ × ℕ := foldedTable 10 3 1000000 99 2273
private def table (k : ℕ) := (data.1 >>> (k*62)) % 4611686018427387904
private def edges (k i : ℕ) := (data.2 >>> ((k*10+i)*32)) % 4294967296

set_option maxHeartbeats 30000000 in
public theorem drift_ten : Nonempty (Drift 10 3 1000000 1951157) := by
  apply checked (N := 2273) (by decide) table edges (by decide +kernel)
  apply blocks (B := 128) (M := 18) (by decide) (by decide)
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Folded
