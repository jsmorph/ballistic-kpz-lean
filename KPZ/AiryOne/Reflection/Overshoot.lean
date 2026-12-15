module

public import KPZ.AiryOne.Reflection.Majorant
public import KPZ.AiryOne.Reflection.Bound

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint


variable {n : ℕ} {left : Bool} {lam : ℂ} {z δ ε : ℝ} {w : wedgeGrid (flat n) → ℝ}

theorem increment_le (hz : 0 ≤ z) {i : (flat n).sites}
    (h : scatterFirstHit (flat n) left i z w)
    (hx : z + gridBrownian _ w (scatterSite (flat n) i) < 0) :
    w (scatterSite (flat n) i) ≤ z + gridBrownian _ w (scatterSite (flat n) i) := by
  rcases h.1.eq_or_lt with h₀|hi
  · have hi : (i:ℝ) = 0 := by cases left <;> simpa [sideDistance,eq_comm] using h₀
    simp [gridBrownian,scatterSite,hi,hz.not_gt] at hx
  obtain ⟨j,hj,he⟩ := previous i hi
  have hj' := h.2.2 j hj (he.trans_lt (sub_lt_self _ (one_div_pos.mpr (radius_pos n))))
  rw [← single_step w hj he]
  rw [height] at hj'
  linarith only [hj']

theorem weight_diff {J : Finset ℝ} (i : J) (v : J → ℝ) (hl : 0 ≤ (lam^2).re) (z : ℝ) :
    ‖scatterWeightAt i lam z v - scatterWeightAt i (-lam) z v‖ ≤
      ‖Complex.exp (lam * ↑(z + gridBrownian J v i)) -
        Complex.exp (-lam * ↑(z + gridBrownian J v i))‖ := by
  unfold scatterWeightAt
  rw [neg_sq,sub_eq_add_neg (_ * _ : ℂ),sub_eq_add_neg (-lam * _),Complex.exp_add,
    Complex.exp_add,← sub_mul,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Complex.norm_exp,exp_le_one_iff,Complex.neg_re,neg_nonpos,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  exact mul_nonneg (abs_nonneg _) hl

theorem large_hit (hz : 0 ≤ z) (hl : 0 ≤ lam.re) (hδ : 0 < δ) (hn : lam.re ≤ rate δ n)
    {i : (flat n).sites} (hh : scatterFirstHit (flat n) left i z w)
    (hx : z + gridBrownian _ w (scatterSite (flat n) i) ≤ -δ) :
    ‖Complex.exp (lam * ↑(z + gridBrownian _ w (scatterSite (flat n) i))) -
        Complex.exp (-lam * ↑(z + gridBrownian _ w (scatterSite (flat n) i)))‖ ≤
      majorant lam.re δ n w := by
  let j := scatterSite (flat n) i
  let x := z + gridBrownian _ w j
  have hi : x < 0 := hx.trans_lt (neg_neg_of_pos hδ)
  have hw : w j ≤ x := increment_le hz hh hi
  apply le_trans _ (Finset.single_le_sum
    (f := fun i => penalty lam.re δ n i w) (fun i _ => by unfold penalty; positivity)
    (Finset.mem_univ i))
  refine (norm_sub_le _ _).trans ?_
  simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.neg_re]
  have hp : 0 ≤ rate δ n := hl.trans hn
  have he : exp (-lam.re * x) ≤ exp (-δ * (rate δ n - lam.re)) * exp (-rate δ n * w j) := by
    rw [← exp_add,exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hw hp,
      mul_le_mul_of_nonneg_right (show x ≤ -δ from hx) (sub_nonneg.mpr hn)]
  have h' : exp (lam.re * x) ≤ exp (-lam.re * x) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_self hl) hi.le)
  unfold penalty
  rw [mul_assoc,two_mul]
  exact add_le_add (h'.trans he) he

theorem stopped_diff (hz : 0 ≤ z) (hl : 0 ≤ lam.re) (hd : 0 ≤ (lam^2).re)
    (hε : 0 < ε) (hδ : 0 < δ) (hn : lam.re ≤ rate δ n)
    (hs : ∀ x : ℝ, |x| < δ → ‖Complex.exp (lam * x) - Complex.exp (-lam * x)‖ ≤ ε) :
    ‖stopped n left lam z w - stopped n left (-lam) z w‖ ≤ ε + majorant lam.re δ n w := by
  have hm := majorant_nonneg lam.re δ n w
  by_cases hh : scatterSideHit (flat n) left z w
  · obtain ⟨i,hi⟩ := (scatterSideHit_iff_firstHit _ _ _ _).mp hh
    rw [stopped_hit hi,stopped_hit hi]
    apply le_trans (weight_diff _ _ hd _)
    rcases le_or_gt (z + gridBrownian _ w (scatterSite (flat n) i)) (-δ) with hx|hx
    · exact (large_hit hz hl hδ hn hi hx).trans (le_add_of_nonneg_left hε.le)
    apply le_trans (hs _ (abs_lt.mpr ⟨hx,hi.2.1.trans_lt hδ⟩))
    exact le_add_of_nonneg_right hm
  simpa only [stopped_miss hh,sub_zero,norm_zero] using add_nonneg hε.le hm

end
end KPZ.AiryOne.Reflection
