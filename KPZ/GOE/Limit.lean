module

public import KPZ.GOE.Spectrum
public import KPZ.GOE.Fredholm
public import KPZ.GOE.Moments
public import PaperLib.Probability.RandomMatrixUniversality.GOEEdgeLimit

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

theorem matrix_limit : MatrixLimit := by
  intro s
  rw [fredholm_eq]
  simp_rw [edge_probability]
  exact goe_tracy_widom_edge_law_zfc s

def tracyWidom : ProbabilityMeasure ℝ := matrix_limit.limit

theorem tracyWidom_edge : IsTracyWidomGOE tracyWidom :=
  matrix_limit.identify

theorem tracyWidom_cdf (s : ℝ) :
    (tracyWidom : Measure ℝ).real (Set.Iic s) = airyHankelCdf s :=
  (matrix_limit.cdf s).trans (fredholm_eq s)

theorem tracyWidom_moments (k : ℕ) :
    Integrable (fun x => x ^ k) (tracyWidom : Measure ℝ) :=
  moments matrix_limit.cdf k

theorem tracyWidom_variance : 0 < lawVariance tracyWidom := matrix_limit.nontrivial

theorem tracyWidom_tail : GOERightTail (tracyWidom : Measure ℝ) := matrix_limit.tail

theorem tracyWidom_laplace :
    Tendsto (fun q : ℝ => log (∫ x, exp (q*x) ∂(tracyWidom : Measure ℝ)) / q^3)
      atTop (𝓝 (1/3)) := tracyWidom_tail.laplace

end
end KPZ.GOE
