module

public import KPZ.Fields.EscapeIteration
public import KPZ.Fields.PowerBounds
public import KPZ.Intervals.Symmetry

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}
  {P Q : Ω → Prop} {c d : ℝ}

def Except (μ : Measure Ω) (c : ℝ) (P : Ω → Prop) :=
  μ.real {ω | ¬P ω} ≤ c

namespace Except

theorem of_ae (h : ∀ᵐ ω ∂μ, P ω) : Except μ 0 P := by
  rw [Except,measureReal_def,ae_iff.mp h,ENNReal.toReal_zero]

theorem mono (h : Except μ c P) (hd : c ≤ d) : Except μ d P :=
  le_trans h hd

variable [IsProbabilityMeasure μ]

theorem imp (h : Except μ c P) (hf : ∀ ω, P ω → Q ω) : Except μ c Q :=
  le_trans (measureReal_mono (fun ω => mt (hf ω)) (measure_ne_top _ _)) h

theorem eventually (h : Except μ c P) (hf : ∀ᵐ ω ∂μ, P ω → Q ω) : Except μ c Q := by
  apply le_trans _ h
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  exact hf.mono fun _ hi => mt hi

theorem and (h : Except μ c P) (g : Except μ d Q) :
    Except μ (c+d) (fun ω => P ω ∧ Q ω) := by
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add h g))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn
  exact or_iff_not_imp_left.mpr fun he hq => hn ⟨by_contra he,hq⟩

theorem pull {f : Ξ → Ω} (h : Except μ c P) (hf : MeasurePreserving f ν μ) :
    Except ν c (fun x => P (f x)) :=
  le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le {ω | ¬P ω})) h

end Except

end
end KPZ.Comparison.Endpoint
