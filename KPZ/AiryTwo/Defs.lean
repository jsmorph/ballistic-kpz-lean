/-
Adapted from Scott Armstrong, KPZ-directed-landscape, Apache-2.0.
https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/KPZFixedPoint/SingleWedge/OffSite.lean
The height shift and the conjugating factor depend on each observation site.
-/
module

public import KPZDirectedLandscape.Airy.Vertical.Ai

@[expose] public section

namespace KPZ.AiryTwo

open KPZDirectedLandscape MeasureTheory Set
noncomputable section

def extended (x y u v : ℝ) : ℝ :=
  (∫ s in Ici (0 : ℝ), Real.exp ((y-x)*s) * Airy.airyAi (u+s) * Airy.airyAi (v+s)) -
    if x < y then
      Real.exp (-((u-v)^2)/(4*(y-x)) - (y-x)*(u+v)/2 + (y-x)^3/12) /
        Real.sqrt (4*Real.pi*(y-x))
    else 0

variable {m : ℕ} (ξ : Fin m → ℝ)

def kernel (u v : Fin m × ℝ) : ℝ := extended (ξ u.1) (ξ v.1) u.2 v.2

def shift (u : Fin m × ℝ) : Fin m × ℝ := (u.1,u.2 + (ξ u.1)^2)

def weight (u : Fin m × ℝ) : ℝˣ :=
  Units.mk0 (Real.exp ((ξ u.1)^3/3 - ξ u.1 * (shift ξ u).2)) (Real.exp_ne_zero _)

end
end KPZ.AiryTwo
