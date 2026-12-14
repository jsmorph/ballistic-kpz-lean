module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace KPZ.Entropy

open MeasureTheory Real ProbabilityTheory Filter Topology
noncomputable section

theorem exp_ratio_bound {G : ℝ → ℝ} (hz : G 0 = 0) (hd : Differentiable ℝ G)
    (h : ∀ t : ℝ, 0 < t → (1 - exp (-t)) * deriv G t ≤ G t)
    {t : ℝ} (ht : 0 < t) : G t ≤ (exp t - 1) * deriv G 0 := by
  let R (s : ℝ) := G s / (exp s - 1)
  have hp {s : ℝ} (hs : 0 < s) : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have dr {s : ℝ} (hs : 0 < s) :
      HasDerivAt R ((deriv G s * (exp s - 1) - G s * exp s) / (exp s - 1)^2) s :=
    (hd s).hasDerivAt.div ((Real.hasDerivAt_exp s).sub_const 1) (hp hs).ne'
  have dm : DifferentiableOn ℝ R (Set.Ioi 0) :=
    fun _ hs => (dr hs).differentiableAt.differentiableWithinAt
  have ha : AntitoneOn R (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) dm.continuousOn
      (dm.mono interior_subset) ?_
    intro s hs
    have hs' : 0 < s := interior_subset hs
    rw [(dr hs').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hv := mul_le_mul_of_nonneg_right (h s hs') (exp_pos s).le
    rw [mul_right_comm,sub_mul,one_mul,exp_neg,inv_mul_cancel₀ (exp_pos s).ne'] at hv
    rw [mul_comm (deriv G s)]
    exact sub_nonpos.mpr hv
  have he : HasDerivAt exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hl : Tendsto R (𝓝[>] 0) (𝓝 (deriv G 0)) := by
    have hu := (hasDerivAt_iff_tendsto_slope.mp (hd 0).hasDerivAt).div
      (hasDerivAt_iff_tendsto_slope.mp he) one_ne_zero
    rw [div_one] at hu
    refine (hu.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    simp only [Pi.div_apply,slope_def_field,hz,exp_zero,sub_zero,R]
    exact div_div_div_cancel_right₀ hs'.ne' _ _
  rw [mul_comm]
  apply (div_le_iff₀ (hp ht)).mp
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds ht)] with s hs hst
  exact ha hs ht (le_of_lt hst)

end
end KPZ.Entropy
