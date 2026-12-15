module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerrePoly

@[expose] public section

namespace KPZ.Laguerre

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped NNReal
noncomputable section

variable {n m : ℕ} {u : ℝ}

def p (i : ℕ) (x : ℝ) := (-1:ℝ)^i * laguerrePoly 0 i x

def phi (i : ℕ) (x : ℝ) := (-1:ℝ)^i * laguerrePhi 0 i x

def reflected (u : ℝ) (i : ℕ) (x : ℝ) := phi i x - phi i (2*u-x)

def tail (u : ℝ) (i j : ℕ) :=
  ∫ x in Ioi (2*u), phi i x * phi j x

def entry (u : ℝ) (i j : ℕ) :=
  phi (i+j) (2*u) + phi (i+j+1) (2*u) + tail u i j

end
end KPZ.Laguerre
