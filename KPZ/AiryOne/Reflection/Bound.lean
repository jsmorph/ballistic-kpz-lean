module

public import KPZ.AiryOne.Reflection.Stopped

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint


theorem norm_weight {J : Finset ℝ} (i : J) (lam : ℂ) (z : ℝ) (w : J → ℝ) :
    ‖scatterWeightAt i lam z w‖ =
      exp (lam.re * (z + gridBrownian J w i) - |(i:ℝ)| * (lam^2).re) := by
  simp [scatterWeightAt,Complex.norm_exp,Complex.mul_re]

theorem real_weight {J : Finset ℝ} (i : J) (D z : ℝ) (w : J → ℝ) :
    (scatterWeightAt i (-(D:ℂ)) z w).re =
      exp (-D * (z + gridBrownian J w i) - |(i:ℝ)| * D^2) := by
  unfold scatterWeightAt
  rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,← Complex.ofReal_exp,Complex.ofReal_re,neg_sq]

def discount (n : ℕ) (left : Bool) (D z : ℝ) (w : wedgeGrid (flat n) → ℝ) : ℝ :=
  (stopped n left (-(D:ℂ)) z w).re

variable (n : ℕ) (left : Bool) (D z : ℝ)

theorem integrable_discount :
    Integrable (discount n left D z) (gridGaussian (wedgeGrid (flat n))) :=
  (integrable_stopped n left (-(D:ℂ)) z).re

theorem integral_discount :
    (∫ w, discount n left D z w ∂gridGaussian (wedgeGrid (flat n))) ≤ exp (-D*z) := by
  let i := scatterTerminalSite (flat n) left
  let lam : ℂ := -(D:ℂ)
  let g := gridGaussian (wedgeGrid (flat n))
  have ht := integrable_terminal n left lam z
  have hi := integrable_scatterWeightAt i lam z
  have he : exp (-D*z) = RCLike.re (∫ w, scatterWeightAt i lam z w ∂g) := by
    rw [integral_scatterWeightAt]
    change _ = (Complex.exp (-(D:ℂ) * z)).re
    rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.ofReal_re]
  change (∫ w, RCLike.re (stopped n left lam z w) ∂g) ≤ _
  rw [integral_re (integrable_stopped n left lam z),integral_stopped,he,← integral_re hi,
    transform,← integral_re ht]
  refine integral_mono ht.re hi.re fun w => ?_
  unfold scatterTerminalHit
  split
  · exact le_rfl
  change (0:ℝ) ≤ (scatterWeightAt i (-(D:ℂ)) z w).re
  rw [real_weight]
  exact (exp_pos _).le

variable {D z} {lam : ℂ}

theorem discount_ge (hD : 0 ≤ D) {w : wedgeGrid (flat n) → ℝ}
    {i : (flat n).sites} (hh : scatterFirstHit (flat n) left i z w) :
    exp (-|(i:ℝ)| * D^2) ≤ discount n left D z w := by
  unfold discount
  rw [stopped_hit hh,real_weight,exp_le_exp,neg_mul]
  have hn := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hD) hh.2.1
  simpa only [zero_sub,scatterSite] using sub_le_sub hn (le_refl (|(i:ℝ)| * D^2))

theorem bound (hl : 0 ≤ lam.re) (hD : 0 ≤ D) (hd : D^2 ≤ (lam^2).re) :
    ‖transform n left lam z‖ ≤ exp (-D*z) := by
  rw [← integral_stopped]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono (integrable_stopped n left lam z).norm (integrable_discount n left D z)
      ?_).trans (integral_discount n left D z)
  intro w
  by_cases hh : scatterSideHit (flat n) left z w
  · obtain ⟨i,hi⟩ := (scatterSideHit_iff_firstHit _ _ _ _).mp hh
    refine le_trans ?_ (discount_ge n left hD hi)
    dsimp only
    rw [stopped_hit hi,norm_weight,exp_le_exp,neg_mul]
    simpa only [zero_sub,scatterSite] using sub_le_sub (mul_nonpos_of_nonneg_of_nonpos hl hi.2.1)
      (mul_le_mul_of_nonneg_left hd (abs_nonneg (i:ℝ)))
  simp [discount,stopped_miss hh]

end
end KPZ.AiryOne.Reflection
