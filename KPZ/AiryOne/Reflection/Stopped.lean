module

public import KPZ.AiryOne.Reflection.Grid

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint


def transform (n : ℕ) (left : Bool) (lam : ℂ) (z : ℝ) : ℂ :=
  ∫ w, scatterTerminalHit (flat n) left lam z w ∂gridGaussian (wedgeGrid (flat n))

def stopped (n : ℕ) (left : Bool) (lam : ℂ) (z : ℝ)
    (w : wedgeGrid (flat n) → ℝ) : ℂ :=
  ∑ i : (flat n).sites, if scatterFirstHit (flat n) left i z w then
      scatterWeightAt (scatterSite (flat n) i) lam z w else 0

variable {n : ℕ} {left : Bool} {lam : ℂ} {z : ℝ} {w : wedgeGrid (flat n) → ℝ}

theorem stopped_hit {i : (flat n).sites} (hi : scatterFirstHit (flat n) left i z w) :
    stopped n left lam z w = scatterWeightAt (scatterSite (flat n) i) lam z w := by
  unfold stopped
  rw [Finset.sum_eq_single i,ite_eq_left hi]
  · exact fun j _ h => ite_eq_right (fun hj => h (scatterFirstHit_unique hj hi))
  simp

theorem stopped_miss (h : ¬scatterSideHit (flat n) left z w) :
    stopped n left lam z w = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => h ⟨i,hi.1,hi.2.1⟩

variable (n left lam z)

theorem integrable_hit (i : (flat n).sites) (j : wedgeGrid (flat n)) :
    Integrable (fun w => if scatterFirstHit (flat n) left i z w then
        scatterWeightAt j lam z w else 0) (gridGaussian (wedgeGrid (flat n))) :=
  (integrable_scatterWeightAt j lam z).indicator
    (measurableSet_scatterFirstHit (flat n) left i measurable_const measurable_id)

theorem integrable_terminal : Integrable (scatterTerminalHit (flat n) left lam z)
    (gridGaussian (wedgeGrid (flat n))) := by
  unfold scatterTerminalHit
  simp_rw [scatterSideHit_if_eq_sum]
  exact integrable_finsetSum _ fun i _ => integrable_hit n left lam z i _

theorem integrable_stopped : Integrable (stopped n left lam z) (gridGaussian (wedgeGrid (flat n))) :=
  integrable_finsetSum _ fun i _ => integrable_hit n left lam z i _

theorem integral_stopped :
    (∫ w, stopped n left lam z w ∂gridGaussian (wedgeGrid (flat n))) =
      transform n left lam z := by
  unfold transform stopped scatterTerminalHit
  simp_rw [scatterSideHit_if_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_hit n left lam z i _),
    integral_finsetSum _ (fun i _ => integrable_hit n left lam z i _)]
  exact Finset.sum_congr rfl fun i _ => (integral_scatterWeightAt_firstHit _ _ _ _ _).symm

variable {z}

theorem nonpos (hz : z ≤ 0) : transform n left lam z = Complex.exp (lam*z) := by
  have hh (w : wedgeGrid (flat n) → ℝ) : scatterSideHit (flat n) left z w := by
    refine ⟨⟨0,support_zero _⟩,?_,?_⟩
    · simp [sideDistance]
    simpa [gridBrownian,scatterSite] using hz
  simp [transform,scatterTerminalHit,hh,integral_scatterWeightAt]

end
end KPZ.AiryOne.Reflection
