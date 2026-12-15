module

public import KPZ.GaussianLimits.Windows

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}

theorem distribution (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hV : 0 < V) (hD : 0 < D)
    (hv : Response.VarianceRate (Response.stationaryLaw ρ) V) (k : ℕ) :
    TendstoInDistribution (fun i => Response.jointSample k (κ i)) atTop (target k)
      (fun i => Response.sampleLaw V (κ i)) (limit σ ν : Measure Values) := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun j => (measurable_joint _ _).aemeasurable) (measurable_target _).aemeasurable).mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/3/(2*‖f‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 0 < ε/3 := by positivity
  have he' : 2*‖f‖*δ < ε/3 := by
    have h₀ : (2*‖f‖+1)*δ = ε/3 := mul_div_cancel₀ _ (by positivity)
    linarith only [h₀,hδ]
  have hw := Brownian.width_upper hρ hV hv
  obtain ⟨m,hm,hm'⟩ := ((cut_integral_discrete hρ hl h hD hw V k f hδ).and
    (Metric.tendsto_nhds.mp (cut_integral_limit hρ hl k f) _ he)).exists
  have ht := moving (scene_limit hρ hl h hV hD hv) (fun _ => scene_law σ V D _)
    (cut m) (endpoint_limit hl k)
  have ht' := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    ht.forall_aemeasurable ht.aemeasurable_limit).mp ht f
  filter_upwards [hm,Metric.tendsto_nhds.mp ht' _ he] with j hj hj'
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (hj.trans_lt he') hj') hm').trans_eq (by ring))

/-- Joint current and endpoint limits for the independent Gaussian initial walk. -/
theorem joint (hρ : StationarySlopes ρ) (hV : 0 < V) (hD : 0 < D)
    (hv : Response.VarianceRate (Response.stationaryLaw ρ) V)
    (hB : ∀ {κ A W σ ν}, Converges ρ κ A W σ ν → Brownian.Law σ D) :
    Response.JointLimits V D := by
  intro f hf
  obtain ⟨A,W,σ,ν,g,hg,hl⟩ := subsequence hρ hf
  have h := hB hl
  exact ⟨g,hg.tendsto_atTop,limit σ ν,brownian h ν,independent σ ν,drift hρ hl h hD,
    fun k _ => distribution hρ hl h hV hD hv k⟩

end
end KPZ.GaussianLimits
