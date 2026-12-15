module

public import KPZDirectedLandscape.Airy.Vertical.Ai
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

def common (x y u v : ℝ) : ℝ :=
  Airy.airyAi (u+v+(y-x)^2) * Real.exp ((y-x)*(u+v)+2*(y-x)^3/3)

def scaledCommon (c x y u v : ℝ) : ℝ := 1/c * common (x/c^2) (y/c^2) (u/c) (v/c)

def extended (x y u v : ℝ) : ℝ :=
  common x y u v - if x < y then
    Real.exp (-((u-v)^2)/(4*(y-x))) / Real.sqrt (4*Real.pi*(y-x)) else 0

def kernel (ξ : Fin m → ℝ) (u v : Fin m × ℝ) : ℝ :=
  extended (ξ u.1) (ξ v.1) u.2 v.2

def cdf (ξ b : Fin m → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor (kernel ξ) z ∂fredholmMinorMeasure b k

def heightPart (h : FiniteWedge) (x y u v : ℝ) : ℝ :=
  ∫ z, mqrHeightIntegrand h ⟨1,zero_lt_one⟩ ![x,y] (0,u) (1,v) z

end
end KPZ.AiryOne
