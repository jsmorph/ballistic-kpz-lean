module

public import KPZ.AiryOne.Reflection.Overshoot

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint


local instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

variable (left : Bool) {z : ℝ} {lam : ℂ}

theorem terminal_bound (n : ℕ) (hl : 0 ≤ lam.re) :
    ‖transform n left (-lam) z - Complex.exp (-lam*z)‖ ≤
      exp (-(radius n * (lam^2).re)) := by
  let i := scatterTerminalSite (flat n) left
  rw [← integral_scatterWeightAt i,transform,
    ← integral_sub (integrable_terminal _ _ _ _) (integrable_scatterWeightAt _ _ _)]
  refine (norm_integral_le_of_norm_le_const (C := exp (-(radius n * (lam^2).re)))
    (ae_of_all _ ?_)).trans (by simp)
  intro w
  unfold scatterTerminalHit
  split
  · simp [i,(exp_pos _).le]
  next hh =>
    have hi : 0 ≤ sideDistance left i := by
      rw [scatterTerminalSite_distance,wedge_radius]
      exact (radius_pos n).le
    have hx : 0 < z + gridBrownian _ w i := lt_of_not_ge (fun h =>
      hh ⟨⟨i,grid_mem i⟩,hi,h⟩)
    rw [zero_sub,norm_neg,norm_weight,neg_sq,Complex.neg_re,exp_le_exp]
    have ht : |(i:ℝ)| = radius n := terminal_abs _ _
    rw [ht]
    simpa only [zero_sub] using sub_le_sub (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hl) hx.le) (le_refl (radius n * (lam^2).re))

theorem terminal_limit (hl : 0 ≤ lam.re) (hd : 0 < (lam^2).re) :
    Tendsto (fun n => transform n left (-lam) z) atTop (𝓝 (Complex.exp (-lam*z))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (radius_limit.atTop_mul_const hd)))
    (fun n => norm_nonneg _) (fun n => terminal_bound left n hl)

theorem overshoot_limit (hz : 0 ≤ z) (hl : 0 ≤ lam.re) (hd : 0 ≤ (lam^2).re) :
    Tendsto (fun n => transform n left lam z - transform n left (-lam) z) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := half_pos hε
  let f (x : ℝ) := Complex.exp (lam * x) - Complex.exp (-lam * x)
  have hc : ContinuousAt f 0 := by unfold f; fun_prop
  obtain ⟨δ,hδ,hs⟩ := Metric.continuousAt_iff.mp hc (ε/2) he
  have hf (x : ℝ) (hx : |x| < δ) : ‖f x‖ ≤ ε/2 := by
    have h := hs (x := x) (by simpa [Real.dist_eq] using hx)
    rw [show f 0 = 0 by simp [f],dist_zero_right] at h
    exact h.le
  filter_upwards [(radius_limit.const_mul_atTop (half_pos hδ)).eventually_ge_atTop lam.re,
    (majorant_limit lam.re hδ).eventually_lt_const he] with n hn hm
  rw [dist_zero_right,← integral_stopped,← integral_stopped,
    ← integral_sub (integrable_stopped _ _ _ _) (integrable_stopped _ _ _ _)]
  refine (norm_integral_le_integral_norm _).trans_lt
    ((integral_mono ((integrable_stopped _ _ _ _).sub (integrable_stopped _ _ _ _)).norm
      ((integrable_const (ε/2)).add (integrable_majorant lam.re δ n))
      (fun w => stopped_diff hz hl hd he hδ hn hf)).trans_lt ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (integrable_majorant _ _ _),integral_const]
  simpa using (add_lt_add_right hm (ε/2)).trans_eq (add_halves ε)

theorem limit (hz : 0 ≤ z) (hl : 0 ≤ lam.re) (hd : 0 < (lam^2).re) :
    Tendsto (fun n => transform n left lam z) atTop (𝓝 (Complex.exp (-lam*z))) := by
  simpa only [sub_add_cancel,zero_add] using
    (overshoot_limit left hz hl hd.le).add (terminal_limit left (z := z) hl hd)

end
end KPZ.AiryOne.Reflection
