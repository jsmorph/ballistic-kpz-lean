module

public import KPZ.ThreeJump.Balance

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

def moment (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) : ℝ :=
  expectation σ ν τ p q (fun x => exp ((p-q)/2*x))

theorem moment_integrable (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    Integrable (fun w => exp ((p-q)/2 * gain τ (kink p q 0) 0 w)) (σ.prod ν : Measure Pair) := by
  let f n w := cap n ((p-q)/2) (gain τ (kink p q 0) 0 w)
  let g n w := ENNReal.ofReal (f n w)
  have hf (n : ℕ) : Jump.Test (exp n) (f n) :=
    (cap_test n _).comp (measurable_gain τ (kink p q 0) 0)
  have hg (n) : Measurable (g n) := (hf n).measurable.ennreal_ofReal
  have hm : Monotone g := fun _ _ hmn _ => ENNReal.ofReal_le_ofReal (exp_monotone
    (min_le_min le_rfl (Nat.cast_le.mpr hmn)))
  refine ⟨(measurable_const.mul (measurable_gain _ _ _)).exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have he (w : Pair) :
      ENNReal.ofReal ‖exp ((p-q)/2 * gain τ (kink p q 0) 0 w)‖ ≤ ⨆ n, g n w := by
    obtain ⟨n,hn⟩ := exists_nat_ge ((p-q)/2 * gain τ (kink p q 0) 0 w)
    apply le_iSup_of_le n
    simp [g,f,cap,min_eq_left hn]
  apply lt_of_le_of_lt (lintegral_mono he)
  rw [lintegral_iSup hg hm]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top
    (r := 1 / (capped σ ν τ 0 p 0 * capped σ ν τ q 0 0)))
  rw [show g n = (fun w => ENNReal.ofReal (f n w)) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal ((hf n).integrable _)
      (ae_of_all _ fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (capped_bound h hs ha τ p q n)

theorem moment_pos (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    0 < moment σ ν τ p q := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
    (moment_integrable h hs ha τ p q)).mpr ?_
  simp [Function.support,exp_ne_zero]

theorem moment_limit (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    Tendsto (capped σ ν τ p q) atTop (𝓝 (moment σ ν τ p q)) := by
  apply tendsto_integral_of_dominated_convergence _
    (fun n => ((cap_test n _).comp (measurable_gain τ (kink p q 0) 0)).measurable.aestronglyMeasurable)
    (moment_integrable h hs ha τ p q)
  · intro n
    filter_upwards with w
    rw [Function.comp_apply,cap,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_monotone (min_le_left _ _)
  filter_upwards with w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((p-q)/2 * gain τ (kink p q 0) 0 w)] with n hn
  exact congrArg exp (min_eq_left hn).symm

theorem residual_limit (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) :
    Tendsto (residual σ ν τ p q) atTop (𝓝 1) := by
  have he : (∫ _ : Pair, (1:ℝ) ∂(σ.prod ν : Measure Pair)) = 1 := by simp
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((remainder_test n _).comp
      (measurable_gain τ (kink (-p) (-q) 0) 0)).measurable.aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with w
    rw [Real.norm_eq_abs]
    exact (remainder_test n _).bound _
  filter_upwards with w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((p-q)/2 * gain τ (kink (-p) (-q) 0) 0 w)] with n hn
  simp [remainder,min_eq_left hn]

theorem cycle (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ) :
    moment σ ν τ 0 p * moment σ ν τ p q * moment σ ν τ q 0 = 1 := by
  have hm := moment_limit h hs ha τ
  have hr := residual_limit σ ν τ
  have ht := tendsto_nhds_unique (((hm 0 p).mul (hm p q)).mul (hm q 0))
    ((((hr 0 p).mul (hr p q)).mul (hr q 0)).congr (fun n => (balance h hs ha τ p q n).symm))
  simpa using ht

end
end KPZ.ThreeJump
