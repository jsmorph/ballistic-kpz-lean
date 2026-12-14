module

public import KPZ.TiltCount
public import KPZ.Tilt.Vector
public import KPZ.Tilted

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real Topology
open scoped NNReal ENNReal
noncomputable section

theorem tilted_integral_bound (p : ℝ) (x : ℤ) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ ω, ENNReal.ofReal (exp (z * tilted p x ω)) ∂clocks t ≤
      ENNReal.ofReal (exp (branching (z*(1+|p|)) * t)) := by
  apply le_trans _ (depthExp_bound t x (by positivity))
  apply lintegral_mono_ae
  filter_upwards [finite_depth t,clocks_consistent t] with ω hd hc
  obtain ⟨B,hB⟩ := ((hd x).tilted_stabilizes hc).exists
  apply le_iSup_of_le B
  rw [← hB p,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (exp_monotone
    (mul_le_mul_of_nonneg_left (tiltBest_upper p (ω B) x) hz))

theorem tilted_exp_integrable (p : ℝ) (x : ℤ) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun ω => exp (z * tilted p x ω)) (clocks t) := by
  refine ⟨by fun_prop,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [norm_of_nonneg (exp_pos _).le]
  exact (tilted_integral_bound p x t hz).trans_lt ENNReal.ofReal_lt_top

theorem tilted_integrable (p : ℝ) (x : ℤ) (t : ℝ≥0) :
    Integrable (tilted p x) (clocks t) := by
  refine (tilted_exp_integrable p x t zero_le_one).mono' (by fun_prop) ?_
  filter_upwards [finite_depth t] with ω hd
  rw [Real.norm_of_nonneg ((hd x).tilted_nonneg p),one_mul]
  linarith [add_one_le_exp (tilted p x ω)]

namespace Tilt

theorem Bound.histories (m : Bound) (B : Box) (t : ℝ≥0) :
    ∫⁻ r, ENNReal.ofReal (amount B initial r 0) ∂historyLaw B t ≤
      ENNReal.ofReal ((m.b initial : ℝ) * exp (rate*t)) := by
  have hr := rate_pos
  have he := weight_moment B.card t (v := B.card + rate) (by positivity)
  rw [add_comm (B.card : ℝ),add_sub_cancel_right,add_comm rate] at he
  rw [history_integral,ENNReal.ofReal_mul (by positivity),← he,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => amount_nonneg B initial r 0),mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (m.test B n _ m.start 0)) _

theorem fits_eventually {ω : Slice} {x : ℤ} (h : FiniteDepth ω x) :
    ∀ᶠ B : Box in atTop, Fits B (ω B) x := by
  obtain ⟨n,hn⟩ := h
  filter_upwards [eventually_ge_atTop (window x (n+3))] with B hB
  intro y hy
  exact hB (mem_window.mpr ((mem_window.mp hy).trans (Nat.add_le_add_right (hn B) 3)))

theorem Bound.exponential (m : Bound) (t : ℝ≥0) :
    (∫ ω, exp (log q * tilted 1 0 ω) ∂clocks t) ≤ m.b initial * exp (rate*t) := by
  let f (B : Box) (ω : Slice) := ENNReal.ofReal (amount B initial (ω B) 0)
  have hmeas (B : Box) : Measurable (f B) :=
    (show Measurable (fun r : History => ENNReal.ofReal (amount B initial r 0))
      from .of_discrete).comp (measurable_pi_apply B)
  have hb (B : Box) : (∫⁻ ω, f B ω ∂clocks t) ≤
      ENNReal.ofReal ((m.b initial : ℝ) * exp (rate*t)) :=
    ((clocks_in t B).lintegral_comp (f := fun r => ENNReal.ofReal (amount B initial r 0))
      .of_discrete).le.trans (m.histories B t)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (tilted_exp_integrable _ _ _ Tilt.log_pos.le)
      (Eventually.of_forall fun _ => (exp_pos _).le)]
  apply le_trans _ ((lintegral_liminf_le (u := atTop) hmeas).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hb).frequently))
  apply lintegral_mono_ae
  filter_upwards [finite_depth t,clocks_consistent t] with ω hd hc
  have h : Tendsto (fun B => f B ω) atTop (𝓝 (ENNReal.ofReal (exp (log q * tilted 1 0 ω)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [fits_eventually (hd 0),(hd 0).tilted_stabilizes hc] with B hf hs
    rw [← hs 1,tiltBest_one]
    simp only [f,amount_of_good (initial_good _ _) hf,Int.cast_zero,sub_zero]
  exact h.liminf_eq.ge

end Tilt
end
end KPZ
