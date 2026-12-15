module

public import KPZ.GaussianLimits.Drift
public import KPZ.GaussianLimits.Localization

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}
open Comparison.Endpoint

def cut (m : ℕ) : C(ℝ × Pair,ℝ × ℝ) :=
  ⟨fun z => (restricted m unitTime (rewind z.2) 0,z.2.1 z.1 - z.2.1 (-z.1)),by fun_prop⟩

def target (k : ℕ) (v : Values) :=
  (Response.continuumCurrent total v,Response.continuumGap k v.2)

@[fun_prop] theorem measurable_target (k : ℕ) : Measurable (target k) :=
  ((Response.measurable_currentAt (Response.drift 0)).comp measurable_total).prodMk
    ((Response.measurable_continuumGap k).comp measurable_snd)

@[fun_prop] theorem measurable_joint (k n : ℕ) : Measurable (Response.jointSample k n) := by
  unfold Response.jointSample Response.sampleGap Response.endpointGap
  have hg := Response.gain_measurable Response.measurable_walk (n:ℝ≥0) 0
  fun_prop

theorem cut_discrete (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hD : 0 < D) (hw : Response.WidthUpper) (V : ℝ≥0)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ j : ℕ in atTop, Except (experiment σ) δ (fun P =>
      cut m (endPoint k (κ j),scene V D (κ j) P) =
        Response.jointSample k (κ j) (coupling V D (κ j) P)) := by
  filter_upwards [compact_gain hw V hδ] with m hm
  filter_upwards [hl.large.eventually hm,hl.positive] with j hj hn
  apply (hj.pull (coupling_law h hD V hn)).eventually
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (pinned hρ hl)] with P hp hx
  exact Prod.ext (restricted_eq hn V D hp hx.1 hx.2)
    (grid_gap hn k V D P.1 (coupling V D (κ j) P).2)

theorem cut_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) (k : ℕ) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair), ∀ᶠ m : ℕ in atTop,
      cut m ((k:ℝ)^2,w) = target k (read (rewind w)) := by
  filter_upwards [hl.rewind_law.quasiMeasurePreserving.ae (Profiles.optimized hρ hl)] with w hw
  have hs := (hw unitTime).1
  have hz : Drift.addDrift (Drift.linearDrift 0) (rewind w) = rewind w := by
    simp [Drift.addDrift]
  have he := (current_eq (p := 0) (w := rewind w) (by rwa [hz])).2
  rw [hz] at he
  filter_upwards [hs.windows 0] with m hm
  refine Prod.ext (hm.trans he.symm) ?_
  change w.1 ((k:ℝ)^2) - w.1 (-((k:ℝ)^2)) =
    readLine w.1 ((k:ℚ)^2) - readLine w.1 (-((k:ℚ)^2))
  simp [readLine]

theorem cut_integral_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (k : ℕ) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun m => ∫ w, f (cut m ((k:ℝ)^2,w)) ∂(σ.prod ν : Measure Pair)) atTop
      (𝓝 (∫ v, f (target k v) ∂(limit σ ν : Measure Values))) := by
  have hμ := (read_law σ ν).comp hl.rewind_law
  have hm : Measurable (fun v => f (target k v)) :=
    f.continuous.measurable.comp (measurable_target k)
  rw [← integral_preserving hμ hm]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun m => (f.continuous.comp ((cut m).curry ((k:ℝ)^2)).continuous).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  filter_upwards [cut_limit hρ hl k] with w hw
  exact tendsto_const_nhds.congr' (hw.mono fun _ hm => congrArg f hm.symm)

theorem cut_integral_discrete (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hD : 0 < D) (hw : Response.WidthUpper) (V : ℝ≥0)
    (k : ℕ) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      dist (∫ X, f (Response.jointSample k (κ j) X) ∂Response.sampleLaw V (κ j))
        (∫ P, f (cut m (endPoint k (κ j),scene V D (κ j) P)) ∂experiment σ) ≤ 2*‖f‖*δ := by
  filter_upwards [cut_discrete hρ hl h hD hw V k hδ] with m hm
  filter_upwards [hm,hl.positive] with j hj hn
  have hμ := coupling_law h hD V hn
  have hm' : Measurable (fun X => f (Response.jointSample k (κ j) X)) :=
    f.continuous.measurable.comp (measurable_joint _ _)
  rw [← integral_preserving hμ hm']
  exact compare_test f ((measurable_joint _ _).comp hμ.measurable)
    (((cut m).curry _).continuous.measurable.comp (scene_law σ _ _ _).measurable) hj

end
end KPZ.GaussianLimits
