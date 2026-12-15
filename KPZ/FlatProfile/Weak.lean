module

public import KPZ.Comparison.Endpoint.Events
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace KPZ.FlatProfile

open MeasureTheory Filter Topology Set Comparison.Endpoint
open scoped NNReal

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem estimate (f : BoundedContinuousFunction E ℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) {X Y : Ω → E} (hx : Measurable X) (hy : Measurable Y)
    {δ : ℝ} (hd : 0 < δ) (hh : Except μ δ fun ω => dist (X ω) (Y ω) ≤ δ) :
    dist (∫ ω, f (X ω) ∂μ) (∫ ω, f (Y ω) ∂μ) ≤ (L+2*‖f‖)*δ := by
  let S := {ω | ¬ dist (X ω) (Y ω) ≤ δ}
  have hs : MeasurableSet S := (measurableSet_le (hx.dist hy) measurable_const).compl
  have hi (Z : Ω → E) (hz : Measurable Z) : Integrable (fun ω => f (Z ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hz).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hu := (integrable_const (μ := μ) (L*δ)).add ((integrable_const (2*‖f‖)).indicator hs)
  rw [dist_eq_norm, ← integral_sub (hi X hx) (hi Y hy)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hi X hx).sub (hi Y hy)).norm hu ?_).trans ?_)
  · intro ω
    by_cases h : ω ∈ S
    · rw [Pi.add_apply,indicator_of_mem h, two_mul]
      exact (norm_sub_le _ _).trans ((add_le_add (f.norm_coe_le_norm _)
        (f.norm_coe_le_norm _)).trans (le_add_of_nonneg_left (by positivity)))
    simp only [Pi.sub_apply]
    rw [Pi.add_apply,indicator_of_notMem h,add_zero,← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (not_not.mp h) L.coe_nonneg)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hs,smul_eq_mul,add_mul]
  exact add_le_add_right ((mul_le_mul_of_nonneg_right (show μ.real S ≤ δ from hh)
    (by positivity : 0 ≤ 2*‖f‖)).trans_eq (mul_comm _ _)) _

theorem converge {X : ℕ → Ω → E} {Y : ℕ → ℕ → Ω → E} {Z : Ω' → E} {U : ℕ → Ω' → E}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ m n, Measurable (Y m n)) (hz : Measurable Z)
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      Except μ δ fun ω => dist (X n ω) (Y m n ω) ≤ δ)
    (hf : ∀ m, TendstoInDistribution (Y m) atTop (U m) (fun _ => μ) ν)
    (hu : ∀ᵐ ω ∂ν, Tendsto (fun m => U m ω) atTop (𝓝 (Z ω))) :
    TendstoInDistribution X atTop Z (fun _ => μ) ν := by
  refine ⟨fun n => (hx n).aemeasurable,hz.aemeasurable,
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro g hg ⟨L,hg'⟩
  let f : BoundedContinuousFunction E ℝ := ⟨⟨g,hg'.continuous⟩,hg⟩
  change Tendsto (fun n => ∫ x, f x ∂μ.map (X n)) atTop (𝓝 (∫ x, f x ∂ν.map Z))
  simp_rw [integral_map (hx _).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hz.aemeasurable f.continuous.aestronglyMeasurable]
  have h₀ := tendstoInDistribution_of_ae_tendsto
    (fun m => (hf m).aemeasurable_limit) hz.aemeasurable hu
  have h₁ := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun m => (hf m).aemeasurable_limit) hz.aemeasurable).mp h₀ f
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt hε' ((L:ℝ)+2*‖f‖)
  obtain ⟨m,hm,hm'⟩ := ((ha δ hd).and (Metric.tendsto_nhds.mp h₁ _ hε')).exists
  have h₂ := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hy m n).aemeasurable) (hf m).aemeasurable_limit).mp (hf m) f
  filter_upwards [hm,Metric.tendsto_nhds.mp h₂ _ hε'] with n hn hn'
  have h₃ := (estimate f hg' (hx n) (hy m n) hd hn).trans_lt hδ
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add h₃ hn') hm').trans_eq (by ring))

end KPZ.FlatProfile
