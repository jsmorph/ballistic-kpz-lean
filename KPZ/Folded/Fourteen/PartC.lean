module

public import KPZ.Folded.Data
import Mathlib.Tactic.FinCases

namespace KPZ.Folded.Packed

set_option Elab.async false
set_option maxHeartbeats 1500000000
set_option maxRecDepth 4096

public theorem batch8 : Batch data 8 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch9 : Batch data 9 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch10 : Batch data 10 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch11 : Batch data 11 := by
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Folded.Packed
