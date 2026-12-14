module

public import KPZ.Folded.Ten
public import KPZ.FoldedDrift

@[expose] public section

namespace KPZ

/-- First row of Proposition 3.1. -/
theorem speed_lower_ten : (1.951157 : ℝ) ≤ speed := by
  obtain ⟨p⟩ := Folded.drift_ten
  have h := p.speed_bound
  norm_num at h
  linarith

end KPZ
