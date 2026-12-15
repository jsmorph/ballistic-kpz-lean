module

public import KPZ.EnvelopeMotion.Slabs
public import KPZ.EnvelopeMotion.Motion
public import KPZ.TimeDelay.Envelope

@[expose] public section

namespace KPZ.EnvelopeMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion
open RealMotion Fields.Contact

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ K : ℝ} {T L : ℝ≥0}

theorem proposition_19_2 (ha : 0 < α) (ha' : α ≤ 1/3) : ShapeBounds α :=
  shape_bounds (TimeDelay.dyadic_control ha') ha.le (by linarith)

theorem lemmas_19_3_19_5 (ha : 0 < α) (ha' : α ≤ 1/3) : MotionBounds α :=
  motion_bounds (TimeDelay.dyadic_control ha') ha.le (by linarith)

end
end KPZ.EnvelopeMotion
