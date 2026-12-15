module

public import KPZ.Folded.Verify
public import KPZ.Folded.Fourteen.PartA
public import KPZ.Folded.Fourteen.PartB
public import KPZ.Folded.Fourteen.PartC
public import KPZ.Folded.Fourteen.PartD
public import KPZ.FoldedDrift
import Mathlib.Tactic.FinCases

namespace KPZ

open Folded Packed

public theorem Folded.drift_fourteen : Nonempty (Drift 14 4 1000000 2004877) := by
  refine Packed.checked (d := data) (by decide +kernel) ?_
  intro b
  fin_cases b
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15

/-- Second row of Proposition 3.1. -/
public theorem speed_lower_fourteen : (2.004877 : ℝ) ≤ speed := by
  obtain ⟨p⟩ := Folded.drift_fourteen
  have h := p.speed_bound
  norm_num at h
  linarith

end KPZ
