module

public import KPZ.StationaryLimit.Scale
public import KPZ.Profiles.Rescale

@[expose] public section

namespace KPZ.StationaryLimit

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Equilibrium Calibration Fields Profiles Interpolation
open Response (VarianceRate stationaryLaw NormBound)
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {σ : LineLaw} {V D : ℝ≥0} {m : ℕ}

/-- The line through the pinned heights at abscissae i/m in diffusive height units. -/
def rescaled (m : ℕ) (w : Profile) : Line :=
  ⟨fun x => line (m*x) (fun i => value i w) / √m,
    (continuous_line (f := fun i _ => value i w) (by fun_prop)
      (fun _ => continuous_const)).div_const _⟩

@[fun_prop]
theorem measurable_rescaled (m : ℕ) : Measurable (rescaled m) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (measurable_line _ (fun i => (continuous_value i).measurable)).div_const _

theorem grid (hm : 0 < m) (w : Profile) (i : ℤ) :
    rescaled m w ((i:ℝ)/m) = value i w / √m := by
  simp only [rescaled,ContinuousMap.coe_mk,mul_div_cancel₀ _ (show 0 < (m:ℝ) from Nat.cast_pos.mpr hm).ne',line_int]

def law (ρ : ProbabilityMeasure Profile) (m : ℕ) : LineLaw := ρ.map (rescaled m)

theorem rescaled_law (ρ : ProbabilityMeasure Profile) (m : ℕ) :
    MeasurePreserving (rescaled m) (ρ : Measure Profile) (law ρ m) :=
  ⟨measurable_rescaled _,rfl⟩

theorem rescale {n : ℕ} (hn : 0 < n) (m : ℕ) (w : Profile) :
    dilation (beta n / √m) (m / spatialWidth n) (scaled n w) = rescaled m w := by
  have hw := spatialWidth_pos (Nat.cast_pos.mpr hn)
  have ha := beta_pos n
  ext x
  change beta n / √m * line (spatialWidth n * (m / spatialWidth n * x)) (coord n) w =
    line (m*x) (fun i => value i w) / √m
  rw [← mul_assoc (spatialWidth n),mul_div_cancel₀ _ hw.ne']
  simp only [line,coord,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_mul_inv]
  field_simp

theorem scale_law {a : ℝ} (hb : Brownian.Law σ D) (ha : a^2 * D = (V:ℝ)) :
    Brownian.Law (σ.map (dilation a 1)) V := by
  have hm := (continuous_dilation a 1).measurable
  constructor
  · constructor
    intro I
    have hi : Measurable (fun f : Line => I.restrict fun x => f x) :=
      Measurable.of_eval fun i => (continuous_eval_const (F := Line) i.val).measurable
    refine ⟨hi.aemeasurable,?_⟩
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hi hm]
    exact (((hb.gaussian.comp_right (fun x : ℝ => 1*x)).smul
      (fun _ => a)).hasGaussianLaw I).isGaussian_map
  · intro x
    rw [ProbabilityMeasure.toMeasure_map,integral_map hm.aemeasurable
      (continuous_eval_const x).aestronglyMeasurable]
    simp only [dilation_apply,integral_const_mul,hb.centered,mul_zero]
  · intro x y
    rw [ProbabilityMeasure.toMeasure_map,covariance_map
      (continuous_eval_const x).aestronglyMeasurable (continuous_eval_const y).aestronglyMeasurable
      hm.aemeasurable]
    simp only [Function.comp_def,dilation_apply,one_mul,covariance_const_mul_left,
      covariance_const_mul_right,hb.cov,← ha]
    ring

theorem standard : ∃ σ : LineLaw, Brownian.Law σ 1 := by
  obtain ⟨σ,hσ,_⟩ := stationary_limit
  have hd := NNReal.coe_pos.mpr standard_pos
  refine ⟨_,scale_law (a := √(Drift.standardRate:ℝ)⁻¹) hσ ?_⟩
  rw [sq_sqrt (by positivity),inv_mul_cancel₀ hd.ne',NNReal.coe_one]

theorem law_limit (hρ : StationarySlopes ρ) (hV : 0 < V) (hv : VarianceRate (stationaryLaw ρ) V)
    (hb : Brownian.Law σ V) :
    Tendsto (law ρ) atTop (𝓝 σ) := by
  obtain ⟨μ,hμ,h⟩ := stationary_limit
  obtain ⟨n,hn,hw,ha⟩ := matching hρ hV hv
  have hd := NNReal.coe_pos.mpr standard_pos
  have he : μ.map (dilation √((V:ℝ)/Drift.standardRate) 1) = σ := by
    refine (scale_law (V := V) hμ ?_).unique hb
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hd.ne']
  have ht := (continuous_dilation_law.tendsto _).comp
    (((h ρ hρ).comp hn).prodMk_nhds (ha.prodMk_nhds hw))
  simp only [Function.comp_def,he] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with m hm
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,lineLaw_eq,
    Measure.map_map (continuous_dilation _ _).measurable (measurable_scaled _)]
  exact congrArg (Measure.map · (ρ : Measure Profile)) (funext (rescale hm m))

theorem distribution (hρ : StationarySlopes ρ) (hV : 0 < V)
    (hv : VarianceRate (stationaryLaw ρ) V) (hb : Brownian.Law σ 1) :
    TendstoInDistribution rescaled atTop (dilation √(V:ℝ) 1)
      (fun _ => (ρ : Measure Profile)) (σ : Measure Line) := by
  have he : Brownian.Law (σ.map (dilation √(V:ℝ) 1)) V :=
    scale_law hb (by rw [NNReal.coe_one,mul_one,sq_sqrt V.coe_nonneg])
  exact ⟨fun _ => (measurable_rescaled _).aemeasurable,
    (continuous_dilation _ _).aemeasurable,law_limit hρ hV hv he⟩

end
end KPZ.StationaryLimit
