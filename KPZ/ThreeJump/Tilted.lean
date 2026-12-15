module

public import KPZ.ThreeJump.Theorem

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

open Set

theorem tilted (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ)
    {f g : ℝ → ℝ} (hf : Jump.Test A f) (hg : Jump.Test B g)
    (he : ∀ x, f x = exp ((p-q)/2*x) * g x) :
    expectation σ ν τ p q f = moment σ ν τ p q * expectation σ ν τ (-p) (-q) g := by
  have hm := moment_limit h hs ha τ
  have hr := residual_limit σ ν τ
  have ht : moment σ ν τ 0 p * expectation σ ν τ p q f * moment σ ν τ q 0 =
      expectation σ ν τ (-p) (-q) g := by
    have hh := tendsto_nhds_unique (((hm 0 p).mul_const (expectation σ ν τ p q f)).mul (hm q 0))
      ((((hr 0 p).mul_const (expectation σ ν τ (-p) (-q) g)).mul (hr q 0)).congr
        (fun n => (tested_balance h hs ha τ p q n hf hg he).symm))
    simpa using hh
  rw [← ht]
  calc
    _ = moment σ ν τ 0 p * moment σ ν τ p q * moment σ ν τ q 0 *
        expectation σ ν τ p q f := by rw [cycle h hs ha,one_mul]
    _ = _ := by ring

private theorem bounded {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    ∃ C, Jump.Test C ((Icc (-(n:ℝ)) n).indicator f) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -(n:ℝ)) (b := (n:ℝ))).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0,hf.measurable.indicator measurableSet_Icc,fun x => ?_⟩
  by_cases hx : x ∈ Icc (-(n:ℝ)) n
  · rw [indicator_of_mem hx,← Real.norm_eq_abs]
    exact (hC x hx).trans (le_max_left _ _)
  rw [indicator_of_notMem hx,abs_zero]
  exact le_max_right _ _

private def cut (τ : Time) (p q : ℝ) (n : ℕ) :=
  (gain τ (kink p q 0) 0) ⁻¹' Icc (-(n:ℝ)) n

private theorem cover (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ) :
    AECover (σ.prod ν : Measure Pair) atTop (cut τ p q) := by
  refine ⟨ae_of_all _ fun w => ?_,fun n => measurableSet_Icc.preimage (measurable_gain _ _ _)⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    |gain τ (kink p q 0) 0 w|] with n hn
  exact abs_le.mp hn

private theorem restrict (σ : LineLaw) (ν : FieldLaw) (τ : Time) (p q : ℝ)
    (n : ℕ) (f : ℝ → ℝ) :
    (∫ w in cut τ p q n, f (gain τ (kink p q 0) 0 w) ∂(σ.prod ν : Measure Pair)) =
      expectation σ ν τ p q ((Icc (-(n:ℝ)) n).indicator f) := by
  rw [← integral_indicator ((cover σ ν τ p q).measurableSet n)]
  apply integral_congr_ae
  filter_upwards with w
  exact indicator_comp_right (g := f) (gain τ (kink p q 0) 0)

theorem weighted (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν)
    (ha : Flat.Adjoint σ ν) (τ : Time) (p q : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hg' : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun w => g (gain τ (kink (-p) (-q) 0) 0 w)) (σ.prod ν : Measure Pair)) :
    let f x := exp ((p-q)/2*x) * g x
    Integrable (fun w => f (gain τ (kink p q 0) 0 w)) (σ.prod ν : Measure Pair) ∧
    expectation σ ν τ p q f = moment σ ν τ p q * expectation σ ν τ (-p) (-q) g := by
  intro f
  have hf : Continuous f := by unfold f; fun_prop
  have hc := cover σ ν τ p q
  have hr := cover σ ν τ (-p) (-q)
  have ht : Tendsto (fun n => ∫ w in cut τ p q n,
      f (gain τ (kink p q 0) 0 w) ∂(σ.prod ν : Measure Pair)) atTop
      (𝓝 (moment σ ν τ p q * expectation σ ν τ (-p) (-q) g)) := by
    refine ((hr.integral_tendsto_of_countably_generated hi).const_mul _).congr fun n => ?_
    rw [restrict,restrict]
    apply Eq.symm
    apply tilted h hs ha τ p q (bounded hf n).choose_spec (bounded hg n).choose_spec
    intro x
    by_cases hx : x ∈ Icc (-(n:ℝ)) n <;> simp [hx,f]
  have hi' := hc.integrable_of_integral_tendsto_of_nonneg_ae _ (fun n => by
    rw [← integrable_indicator_iff (hc.measurableSet n)]
    have hb := ((bounded hf n).choose_spec.comp (measurable_gain τ (kink p q 0) 0)).integrable
      (σ.prod ν : Measure Pair)
    exact hb.congr (ae_of_all _ fun w => (indicator_comp_right (x := w) (g := f)
      (gain τ (kink p q 0) 0)).symm))
    (ae_of_all _ fun w => mul_nonneg (exp_pos _).le (hg' _)) ht
  exact ⟨hi',tendsto_nhds_unique (hc.integral_tendsto_of_countably_generated hi') ht⟩

end
end KPZ.ThreeJump
