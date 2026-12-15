module

public import KPZ.Brownian.Positive

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Equilibrium
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve}
    {σ : LineLaw} {ν : FieldLaw} {V D : ℝ≥0} {ζ : ℝ}

theorem second_grid (ρ : ProbabilityMeasure Profile) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∫ w, scaled n w ((m:ℝ)/spatialWidth n)^2 ∂(ρ : Measure Profile)) =
      varianceAt ρ m / beta n ^ 2 := by
  unfold varianceAt Response.spatialMoment Response.stationaryLaw
  rw [integral_map Response.measurable_realSlopes.aemeasurable
    ((Response.measurable_walk (m:ℤ)).pow_const 2).aestronglyMeasurable]
  simp_rw [← Int.cast_natCast (R := ℝ) m,scaled_grid hn,div_pow,Response.walk_realSlopes]
  exact integral_div _ _

theorem Law.unit (h : Law σ D) (hr : Mixing.RegularLaw σ) :
    (∫ f, f 1 ^ 2 ∂(σ : Measure Line)) = D := by
  have hi := (hr.mem 1).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 8)
  have ha := h.cov 1 1
  rw [covariance_self hi.aemeasurable,variance_eq_sub hi,h.centered] at ha
  norm_num [Pi.pow_apply] at ha
  linarith

theorem floor_moment (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Law σ D) :
    Tendsto (fun j => varianceAt ρ ⌊spatialWidth (κ j)⌋₊ / beta (κ j)^2) atTop (𝓝 (D:ℝ)) := by
  have ht := hl.width_large
  have hz := floor_ratio (ht.eventually_ge_atTop 0) ht (u := 1)
    (tendsto_const_nhds.congr' ((ht.eventually_gt_atTop 0).mono fun _ he => (div_self he.ne').symm))
  obtain ⟨C,_,hC⟩ := moving_bound hρ hl hz (by norm_num : (1:ℝ≥0∞) ≤ 4) (by norm_num)
  rw [← h.unit (Mixing.regular hρ hl)]
  have hh := weak_mean ((hl.evaluate hz).continuous_comp
    (show Continuous (fun x : ℝ => x^2) from continuous_id.pow 2))
    (hC.mono fun _ hj => hj.sq.square_integral)
  apply hh.congr'
  filter_upwards [hl.positive] with j hj
  exact second_grid ρ hj _

theorem width_ratio (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν)
    (h : Law σ D) (hV : 0 < V) (hv : Response.VarianceRate (Response.stationaryLaw ρ) V) :
    Tendsto (fun j => spatialWidth (κ j) / beta (κ j)^2) atTop (𝓝 ((D:ℝ)/V)) := by
  have ht := hl.width_large
  have hz := floor_ratio (ht.eventually_ge_atTop 0) ht (u := 1)
    (tendsto_const_nhds.congr' ((ht.eventually_gt_atTop 0).mono fun _ he => (div_self he.ne').symm))
  have hf := tendsto_nat_floor_atTop.comp ht
  have hm := ((variance_limit hv).comp hf).mul hz
  rw [mul_one] at hm
  have hv' := NNReal.coe_pos.mpr hV
  apply ((floor_moment hρ hl h).div hm hv'.ne').congr'
  filter_upwards [ht.eventually_gt_atTop 0,hf.eventually_gt_atTop 0,
    ((variance_limit hv).comp hf).eventually (lt_mem_nhds hv')] with j hw hm' hc
  change 0 < varianceAt ρ ⌊spatialWidth (κ j)⌋₊ / (⌊spatialWidth (κ j)⌋₊:ℝ) at hc
  have hp : 0 < (⌊spatialWidth (κ j)⌋₊:ℝ) := Nat.cast_pos.mpr hm'
  have hy := (div_pos_iff_of_pos_right hp).mp hc
  have hb := beta_pos (κ j)
  dsimp only [Function.comp_apply,Pi.div_apply]
  field_simp

end
end KPZ.Brownian
