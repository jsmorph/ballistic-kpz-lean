module

public import KPZ.GOE.Airy
public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import RMTFoundations.Airy.KernelDeterminant

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

open RMTFoundations.Airy RMTFoundations.AiryKernel

theorem coefficient (s : ℝ) (k : ℕ) :
    kernelCoefficient halfLineMeasure (fun x y => airyAiReal (x+y+s)) k =
    airyHankelTerm k s / (k.factorial:ℝ) := by
  rw [airy_function,airyHankelTerm_eq_measureFredholmTerm,measureFredholmTerm_def]
  rfl

theorem determinant (s : ℝ) : TW1 s = (airyHankelCdf s : ℂ) := by
  rw [TW1,kernelFredholm,kernelSeries,airyHankelCdf_def,Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [coefficient]
  push_cast
  ring

theorem fredholm_eq (s : ℝ) : TW1R s = airyHankelCdf s := by
  rw [TW1R,determinant,Complex.ofReal_re]

end
end KPZ.GOE
