module

public import KPZ.Geodesics.Free.Discrete
public import KPZ.Calibration.WeakMoments

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}

variable (f : BoundedContinuousFunction ℝ ℝ)

theorem approximate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (h : Except μ c (fun ρ => Y ρ = X ρ)) :
    dist (∫ ρ, f (X ρ) ∂μ) (∫ ρ, f (Y ρ) ∂μ) ≤ 2*‖f‖*c := by
  have hi (Z : Ω → ℝ) (hz : Measurable Z) : Integrable (fun ρ => f (Z ρ)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hz).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [dist_eq_norm,← integral_sub (hi X hx) (hi Y hy)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ρ | ¬Y ρ = X ρ}) (by
    intro ρ hp
    rw [show Y ρ = X ρ from by_contra hp,sub_self])]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*‖f‖))
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro ρ _
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))

theorem windows_limit (he : 0 < η) (hh : ∀ᵐ F ∂(ν : Measure Passage), Coercive η F) :
    Tendsto (fun m => ∫ F, f (window m F) ∂(ν : Measure Passage)) atTop
      (𝓝 (∫ F, f (maximum F) ∂(ν : Measure Passage))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun m => (f.continuous.comp (continuous_window m)).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall fun F => f.norm_coe_le_norm _) ?_
  filter_upwards [hh] with F h
  apply tendsto_const_nhds.congr'
  filter_upwards [h.windows he] with m hm
  rw [hm]

theorem fixed_window (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν))
    (m : ℕ) :
    Tendsto (fun j => ∫ ρ, f (window m (Intrinsic.field (k j) (W (k j)) (A (k j)) ρ)) ∂process)
      atTop (𝓝 (∫ F, f (window m F) ∂(ν : Measure Passage))) := by
  let g := f.compContinuous ⟨window m,continuous_window _⟩
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hf g).congr
  intro j
  rw [law_eq,integral_map (measurable_field _ _ _).aemeasurable g.continuous.aestronglyMeasurable]
  rfl

theorem weak (hc : Fields.CenteredTail) (hs : Scales W A B)
    (ha : ∀ᶠ n in atTop, A n ≤ B*beta n)
    (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν)) :
    TendstoInDistribution (fun j => flat (k j) (A (k j))) atTop maximum
      (fun j => clocks (k j)) (ν : Measure Passage) := by
  have hh : Hypotheses := ⟨angular_contraction,hc,beta_growth,superlinear_loss⟩
  obtain ⟨η,he,hη⟩ := coercive hc hs ha hk hf
  obtain ⟨C,p,hC,hp,hv⟩ := agree hh hs
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun j => (measurable_flat _ _).aemeasurable) measurable_maximum.aemeasurable).mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl : 0 < ε/3 := by positivity
  have hh₀ := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C).const_mul (2*‖f‖)
  rw [mul_zero,mul_zero] at hh₀
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop 1).and (hh₀.eventually (gt_mem_nhds hl))).exists
  change 2*‖f‖*(C*exp (-r)) < ε/3 at hr'
  obtain ⟨m,hm,h₀⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (C*r^p*B)).and
    (Metric.tendsto_nhds.mp (windows_limit f he hη) _ hl)).exists
  filter_upwards [hk.eventually (hv r hr m hm),
    Metric.tendsto_nhds.mp (fixed_window f hf m) _ hl] with j hj h₁
  rw [integral_best f.continuous.measurable]
  have h₂ := approximate f (measurable_best _ _) ((continuous_window _).measurable.comp
    (measurable_field _ _ _)) hj
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (h₂.trans_lt hr') h₁) h₀).trans_eq (by ring))

end Free

end
end KPZ.Geodesics
