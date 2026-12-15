module

public import KPZ.GaussianLimits.Steps
public import KPZ.Brownian.Width
public import KPZ.Response.FixedWindow

@[expose] public section

namespace KPZ.GaussianLimits

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open ProbabilityTheory Profiles KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Equilibrium.Profile} {κ : ℕ → ℕ} {A W : Curve}
  {σ : LineLaw} {ν : FieldLaw} {D V : ℝ≥0}
open Interpolation Calibration Real

def polygon (n : ℕ) (f : Line) : Line where
  toFun x := line (spatialWidth n*x) (fun i => f (node (spatialWidth n) i))
  continuous_toFun := continuous_line (f := fun i _ => f (node (spatialWidth n) i))
    (by fun_prop) fun _ => continuous_const

@[fun_prop] theorem measurable_polygon (n : ℕ) : Measurable (polygon n) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    measurable_line (spatialWidth n*x) (f := fun i (f : Line) => f (node (spatialWidth n) i))
      (fun _ => (continuous_eval_const _).measurable)

theorem polygon_limit (hl : Converges ρ κ A W σ ν) (f : Line) :
    Tendsto (fun j => polygon (κ j) f) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hK.uniformContinuousAt_of_continuousAt f (fun _ _ => f.continuous.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε)))
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl.width_large
  filter_upwards [hl.width_large.eventually_gt_atTop 0,ht.eventually_lt_const hδ]
    with j hw h₀ x hx
  let r := spatialWidth (κ j)
  have he (i : ℤ) (hi : Corner (r*x) i) : |f x - f (node r i)| ≤ ε/2 := by
    rw [← Real.dist_eq]
    have hx' : dist x (node r i) < δ := by
      rw [dist_comm,Real.dist_eq,node,div_sub' hw.ne',abs_div,abs_of_pos hw]
      exact (div_le_div_of_nonneg_right hi.close hw.le).trans_lt h₀
    exact le_of_lt (h (a := (x,node r i)) hx' hx)
  have h₁ := he _ (.inl rfl)
  have h₂ := he _ (.inr rfl)
  change dist (f x) (line (r*x) (fun i => f (node r i))) < ε
  rw [Real.dist_eq,line,smul_eq_mul,smul_eq_mul]
  let a := Int.fract (r*x)
  have ha : 0 ≤ a := Int.fract_nonneg _
  have hb : 0 ≤ 1-a := sub_nonneg.mpr (Int.fract_lt_one _).le
  have hz := add_le_add (mul_le_mul_of_nonneg_left h₁ hb) (mul_le_mul_of_nonneg_left h₂ ha)
  rw [← abs_of_nonneg hb,← abs_of_nonneg ha,← abs_mul,← abs_mul] at hz
  simp only [abs_of_nonneg ha,abs_of_nonneg hb] at hz
  rw [show (1-a)*(ε/2)+a*(ε/2) = ε/2 by ring] at hz
  refine lt_of_le_of_lt ((le_of_eq ?_).trans ((abs_add_le _ _).trans hz)) (half_lt_self hε)
  unfold a
  congr 1
  ring

def factor (V D : ℝ≥0) (n : ℕ) := amplitude V D (spatialWidth n) / beta n

def input (V D : ℝ≥0) (n : ℕ) (f : Line) : Line := factor V D n • polygon n f

@[fun_prop] theorem measurable_input (V D : ℝ≥0) (n : ℕ) : Measurable (input V D n) :=
  (measurable_polygon n).const_smul (factor V D n)

theorem factor_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hV : 0 < V) (hD : 0 < D)
    (hv : Response.VarianceRate (Response.stationaryLaw ρ) V) :
    Tendsto (fun j => factor V D (κ j)) atTop (𝓝 1) := by
  have ht := Brownian.width_ratio hρ hl h hV hv
  have hp := NNReal.coe_pos.mpr hV
  have hq := NNReal.coe_pos.mpr hD
  have he := ((ht.const_mul (V:ℝ)).div_const (D:ℝ)).sqrt
  rw [show (V:ℝ)*(D/V)/D = 1 by field_simp,sqrt_one] at he
  apply he.congr'
  filter_upwards [hl.width_large.eventually_gt_atTop 0] with j hw
  have hb := beta_pos (κ j)
  rw [show (V:ℝ)*(spatialWidth (κ j)/beta (κ j)^2)/D =
      ((V:ℝ)*spatialWidth (κ j)/D)/beta (κ j)^2 by ring,
    sqrt_div (by positivity),sqrt_sq hb.le]
  rfl

theorem input_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Brownian.Law σ D) (hV : 0 < V) (hD : 0 < D)
    (hv : Response.VarianceRate (Response.stationaryLaw ρ) V) :
    Tendsto (fun j => σ.map (input V D (κ j))) atTop (𝓝 σ) := by
  have hf (f : Line) : Tendsto (fun j => input V D (κ j) f) atTop (𝓝 f) := by
    have ht := (factor_limit hρ hl h hV hD hv).smul (polygon_limit hl f)
    rw [one_smul] at ht
    exact ht
  have ht := (tendstoInDistribution_of_ae_tendsto (μ' := (σ : Measure Line))
    (fun j => (measurable_input V D (κ j)).aemeasurable) aemeasurable_id
    (ae_of_all _ hf)).tendsto
  simp only [Measure.map_id] at ht
  apply ht.congr
  intro j
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  rfl

def endPoint (k n : ℕ) := (Response.fixedRadius k n : ℝ)/spatialWidth n

theorem endpoint_limit (hl : Converges ρ κ A W σ ν) (k : ℕ) :
    Tendsto (fun j => endPoint k (κ j)) atTop (𝓝 ((k:ℝ)^2)) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hl.width_large
  have hu := ht.const_add ((k:ℝ)^2)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hl.width_large.eventually_gt_atTop 0] with j hw
    exact (le_div_iff₀ hw).mpr (Response.fixedRadius_lower _ _)
  · filter_upwards [hl.width_large.eventually_gt_atTop 0] with j hw
    rw [endPoint,div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le

theorem input_grid {n : ℕ} (hn : 0 < n) (V D : ℝ≥0) (f : Line) (i : ℤ) :
    input V D n f (node (spatialWidth n) i) = factor V D n * f (node (spatialWidth n) i) := by
  have hw := Response.width_pos_nat hn
  change factor V D n * line (spatialWidth n * ((i:ℝ)/spatialWidth n))
    (fun j => f (node (spatialWidth n) j)) = _
  rw [mul_div_cancel₀ _ hw.ne',line_int]

theorem grid_gap {n : ℕ} (hn : 0 < n) (k : ℕ) (V D : ℝ≥0) (f : Line) (ω : Slice) :
    input V D n f (endPoint k n) - input V D n f (-endPoint k n) =
    (beta n)⁻¹ * Response.sampleGap (Response.fixedRadius k n)
      (steps V D (spatialWidth n) f,ω) := by
  let i := (Response.fixedRadius k n : ℤ)
  have he : endPoint k n = node (spatialWidth n) i := by simp [endPoint,node,i]
  have hm : -endPoint k n = node (spatialWidth n) (-i) := by simp [endPoint,node,i,neg_div]
  rw [hm,he,input_grid hn,input_grid hn,Response.sampleGap,Function.comp_apply,
    Response.endpointGap,Pi.sub_apply,walk_steps,walk_steps]
  unfold i factor
  ring

end
end KPZ.GaussianLimits
