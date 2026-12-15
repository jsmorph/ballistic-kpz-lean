module

public import KPZ.Folded.Data
import Mathlib.Tactic.FinCases

namespace KPZ.Folded.Packed

set_option Elab.async false
set_option maxHeartbeats 1500000000
set_option maxRecDepth 4096

public theorem batch0 : Batch data 0 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch1 : Batch data 1 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch2 : Batch data 2 := by
  intro j
  fin_cases j <;> decide +kernel

public theorem batch3 : Batch data 3 := by
  intro j
  fin_cases j <;> decide +kernel

end KPZ.Folded.Packed
