module

public import KPZ.OnePoint.Deviation
public import KPZ.ResponseTilt.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real
open Calibration Fields Response ResponseTilt
open scoped NNReal
noncomputable section

theorem FlatLimit.coefficient_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : FlatLimit cubeScale a GOE.tracyWidom) (g : FlatLimit cubeScale b GOE.tracyWidom) :
    a = b :=
  tendsto_nhds_unique (h.deviation_ratio ha) (g.deviation_ratio hb)

private theorem common_rate {V : ℝ≥0} {P : ℝ} (hp : 0 < P)
    (ht : Tendsto (fun t : ℝ≥0 => beta t^3 / (t:ℝ)) atTop (𝓝 P))
    (hw : Tendsto (fun t : ℝ≥0 => spatialWidth t / (t:ℝ)^(2/3:ℝ)) atTop
      (𝓝 (4*√3 / V * P^(2/3:ℝ)))) {ρ : ProbabilityMeasure Equilibrium.Profile}
    (hρ : StationarySlopes ρ) :
    Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ)) := by
  obtain ⟨W,κ,a,_,_,_,_,hv,_,ht',hw',_⟩ := theorem_39_1 hρ
  rw [← tendsto_nhds_unique ht ht'] at hw'
  have he := mul_right_cancel₀ (Real.rpow_pos_of_pos hp (2/3:ℝ)).ne'
    (tendsto_nhds_unique hw hw')
  simp only [div_eq_mul_inv] at he
  rw [inv_injective (mul_left_cancel₀ (by positivity : (4*√3:ℝ) ≠ 0) he)]
  exact hv

private theorem height_units {P : ℝ} (hp : 0 < P)
    (ht : Tendsto (fun t : ℝ≥0 => beta t^3 / (t:ℝ)) atTop (𝓝 P)) :
    Tendsto (fun t : ℝ≥0 => cubeScale 12 * beta t / cubeScale t) atTop
      (𝓝 ((12*P)^(1/3:ℝ))) := by
  have he := (ht.const_mul 12).rpow_const (p := (1/3:ℝ)) (Or.inl (by positivity))
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t h
  have hx := beta_pos t
  change (12*(beta t^3/(t:ℝ)))^(1/3:ℝ) = _
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow (by positivity) t.coe_nonneg,
    ← Real.rpow_natCast_mul hx.le]
  norm_num [cubeScale,mul_div_assoc]

private theorem space_units (V : ℝ≥0) {P : ℝ} (hp : 0 < P) :
    (12:ℝ)^(1/6:ℝ) * (4*√3 / V * P^(2/3:ℝ)) = 2 * ((12*P)^(1/3:ℝ))^2 / V := by
  have he : (12:ℝ)^(2/3:ℝ) = 12^(1/6:ℝ) * (2*√3) := by
    have hs : √12 = 2*√3 := by
      rw [show (12:ℝ) = 4*3 by norm_num,sqrt_mul (by norm_num)]
      norm_num
    rw [← hs,sqrt_eq_rpow,← Real.rpow_add (by norm_num)]
    norm_num
  rw [← Real.rpow_mul_natCast (by positivity),show (1/3:ℝ)*↑(2:ℕ) = 2/3 by norm_num,
    Real.mul_rpow (by norm_num) hp.le,he]
  ring

private theorem converted {u : ℝ≥0 → ℝ} {a c : ℝ} (hc : 0 < c) (he : a = c / cubeScale 4)
    (hl : FlatLimit cubeScale a GOE.tracyWidom)
    (ht : Tendsto (fun t => u t / cubeScale t) atTop (𝓝 c)) :
    FlatLimit u (cubeScale 4)⁻¹ GOE.tracyWidom := by
  have hi : Tendsto (fun t => cubeScale t / u t) atTop (𝓝 c⁻¹) := by
    simpa only [inv_div] using ht.inv₀ hc.ne'
  have eq : c⁻¹ * a = (cubeScale 4)⁻¹ := by
    rw [he, ← mul_div_assoc, inv_mul_cancel₀ hc.ne', one_div]
  rw [← eq]
  exact hl.rescale ((eventually_gt_atTop 0).mono fun _ ht => (cubeScale_pos ht).ne') hi

theorem fixed_units :
    ∃ (V : ℝ≥0) (κ a b c : ℝ), 0 < V ∧ 0 < κ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      c^3 = κ*(V:ℝ)^2/2 ∧ b = 2*c^2/V ∧ a = c / cubeScale 4 ∧
      (∀ ρ, StationarySlopes ρ →
        Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) ∧
      Tendsto (fun n : ℕ => deriv (deriv (expectedGain V n)) 0 / n) atTop (𝓝 κ) ∧
      Tendsto (fun t : ℝ≥0 => cubeScale 12 * beta t / cubeScale t) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ≥0 => (12:ℝ)^(1/6:ℝ) * spatialWidth t / (t:ℝ)^(2/3:ℝ))
        atTop (𝓝 b) ∧
      FlatLimit cubeScale a GOE.tracyWidom ∧
      FlatLimit (fun t => cubeScale 12 * beta t) (cubeScale 4)⁻¹ GOE.tracyWidom ∧
      FlatLimit (fun t => c * cubeScale t) (cubeScale 4)⁻¹ GOE.tracyWidom := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨V,κ,a,hV,hκ,ha,ha3,_,hk,hβ,hw,hl⟩ := theorem_39_1 hρ
  let P := κ*(V:ℝ)^2/24
  let c := (12*P)^(1/3:ℝ)
  have hv := NNReal.coe_pos.mpr hV
  have hp : 0 < P := by unfold P; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc3 : c^3 = κ*(V:ℝ)^2/2 := by
    unfold c
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    unfold P
    ring
  have he : a = c / cubeScale 4 := by
    apply (pow_left_inj₀ ha.le (div_pos hc (cubeScale_pos (by norm_num))).le
      (by decide : 3 ≠ 0)).mp
    rw [div_pow,cubeScale_cube,hc3,ha3]
    norm_num
    ring
  have hh := height_units hp hβ
  refine ⟨V,κ,a,2*c^2/V,c,hV,hκ,ha,by positivity,hc,hc3,rfl,he,
    fun _ h => common_rate hp hβ hw h,hk.congr fun n => by rw [response_eq hV],
    hh,?_,hl,converted hc he hl hh,converted hc he hl ?_⟩
  · rw [show 2*c^2/V = _ from (space_units V hp).symm]
    simpa only [P,mul_div_assoc] using hw.const_mul ((12:ℝ)^(1/6:ℝ))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mul_div_cancel_right₀ c (cubeScale_pos ht).ne').symm

end
end KPZ
