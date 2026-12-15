module

public import KPZ.Folded.Data
import Mathlib.Tactic.FinCases

namespace KPZ.Folded.Packed

set_option Elab.async false
set_option maxHeartbeats 1500000000
set_option maxRecDepth 4096

public theorem batch12 : Batch data 12 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch13 : Batch data 13 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch14 : Batch data 14 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch15 : Batch data 15 := by
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Folded.Packed
