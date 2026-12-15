module

public import KPZ.Drift.Segment

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}

theorem finite (h : Brownian.Law σ V) (x : ℝ) :
    MemLp (fun f : Line => f x) 2 (σ : Measure Line) :=
  (h.gaussian.hasGaussianLaw_eval x).memLp (by norm_num)

theorem gap_gaussian (h : Brownian.Law σ V) (a b : ℝ) :
    HasGaussianLaw (gap a b) (σ : Measure Line) :=
  h.gaussian.hasGaussianLaw_fun_sub (s := b) (t := a)

theorem gap_cov (h : Brownian.Law σ V) (hab : a ≤ b) (x : ℝ) :
    covariance (fun f => f x) (gap a b) (σ : Measure Line) =
      (V:ℝ) * segment a b 1 x := by
  change covariance _ ((fun f : Line => f b) - fun f => f a) _ = _
  rw [covariance_sub_right (finite h x) (finite h _) (finite h _),h.cov,h.cov,segment_abs hab]
  ring

theorem gap_variance (h : Brownian.Law σ V) (hab : a ≤ b) :
    variance (gap a b) (σ : Measure Line) = (V:ℝ)*(b-a) := by
  rw [← covariance_self (gap_gaussian h a b).aemeasurable]
  have hg := (gap_gaussian h a b).memLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  apply (covariance_sub_left (finite h b) (finite h a) hg).trans
  rw [gap_cov h hab,gap_cov h hab,← mul_sub,segment_change hab,one_mul]

theorem gap_law (h : Brownian.Law σ V) (hab : a ≤ b) :
    MeasurePreserving (gap a b) (σ : Measure Line) (gaussianReal 0 (V*(b-a).toNNReal)) := by
  refine ⟨(continuous_gap _ _).measurable,?_⟩
  have hm : (∫ f, gap a b f ∂(σ : Measure Line)) = 0 := by
    unfold gap
    rw [integral_sub (h.gaussian.hasGaussianLaw_eval _).integrable
      (h.gaussian.hasGaussianLaw_eval _).integrable,h.centered,h.centered,sub_zero]
  rw [(gap_gaussian h a b).map_eq_gaussianReal,gap_variance h hab,hm]
  congr 1
  apply NNReal.eq
  rw [coe_toNNReal _ (mul_nonneg V.coe_nonneg (sub_nonneg.mpr hab)),NNReal.coe_mul,
    coe_toNNReal _ (sub_nonneg.mpr hab)]

def bridge (a b : ℝ) (f : Line) : Line :=
  ⟨fun x => f x - segment a b 1 x / (b-a) * gap a b f,by fun_prop⟩

@[fun_prop] theorem measurable_bridge (a b : ℝ) : Measurable (bridge a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (continuous_eval_const x).measurable.sub
    (measurable_const.mul (continuous_gap a b).measurable)

private theorem bridge_gaussian (h : Brownian.Law σ V) (a b : ℝ) :
    IsGaussianProcess (Sum.elim (fun x : ℚ => fun f => bridge a b f x)
      (fun _ : Unit => gap a b)) (σ : Measure Line) := by
  apply h.gaussian.of_isGaussianProcess
  rintro (x|u)
  · let I : Finset ℝ := {(x:ℝ),a,b}
    let P (y : I) : (I → ℝ) →L[ℝ] ℝ := .proj y
    refine ⟨I, P ⟨x,by simp [I]⟩ -
      (segment a b 1 x / (b-a)) • (P ⟨b,by simp [I]⟩ - P ⟨a,by simp [I]⟩),?_⟩
    exact fun _ => rfl
  · let I : Finset ℝ := {a,b}
    let P (y : I) : (I → ℝ) →L[ℝ] ℝ := .proj y
    exact ⟨I,P ⟨b,by simp [I]⟩ - P ⟨a,by simp [I]⟩,fun _ => rfl⟩

theorem rational_embedding : MeasurableEmbedding (fun f : Line => fun x : ℚ => f x) := by
  have hm : Measurable (fun f : Line => fun x : ℚ => f x) :=
    measurable_pi_iff.mpr fun x => (continuous_eval_const (x:ℝ)).measurable
  apply hm.measurableEmbedding
  intro f g h
  exact DFunLike.coe_injective (Rat.denseRange_cast.equalizer f.continuous g.continuous h)

theorem bridge_independent (h : Brownian.Law σ V) (hab : a < b) :
    IndepFun (bridge a b) (gap a b) (σ : Measure Line) := by
  have hg := (gap_gaussian h a b).memLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hv := (gap_gaussian h a b).aemeasurable
  have hi := (bridge_gaussian h a b).indepFun_of_covariance_eq_zero
    (fun x => ((continuous_eval_const (x:ℝ)).measurable.comp
      (measurable_bridge a b)).aemeasurable) (fun _ => hv)
  have hc (x : ℚ) (_ : Unit) :
      covariance (fun f => bridge a b f x) (gap a b) (σ : Measure Line) = 0 := by
    have ht := covariance_sub_left (finite h x)
      (hg.const_mul (segment a b 1 x/(b-a))) hg
    rw [covariance_const_mul_left,covariance_self hv,gap_variance h hab.le,gap_cov h hab.le] at ht
    apply ht.trans
    have := sub_pos.mpr hab
    field_simp
    ring
  have he := (hi hc).comp rational_embedding.measurable_invFun (measurable_pi_apply ())
  simpa only [Function.comp_def,rational_embedding.leftInverse_invFun _] using he

end
end KPZ.Drift
