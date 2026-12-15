module

public import KPZ.Folded.Data
import Mathlib.Tactic.FinCases

namespace KPZ.Folded.Packed

set_option Elab.async false
set_option maxHeartbeats 1500000000
set_option maxRecDepth 4096

public theorem batch4 : Batch data 4 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch5 : Batch data 5 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch6 : Batch data 6 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch7 : Batch data 7 := by
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Folded.Packed
