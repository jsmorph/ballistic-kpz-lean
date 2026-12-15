module

public import KPZ.RegularLoss.Theorem
public import KPZ.OnePoint.Units

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Filter Topology Real
open Calibration Fields Response ResponseTilt
open scoped NNReal
noncomputable section

private theorem loss_of_angles {χ : ℝ}
    (h : Tendsto (fun t => loss (angularWidth t) / angularWidth t^2) atTop (𝓝 χ)) :
    Tendsto (fun z => loss z / z^2) (𝓝[≠] 0) (𝓝 χ) := by
  have hw := (tendsto_nhdsWithin_iff.mp regular_loss.angular_tendsto).1
  apply tendsto_iff_eventually.mpr
  intro p hp
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (h.eventually hp))
  have ha' := (ha a le_rfl).1
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0:ℝ)
      (angularWidth_pos ha')))] with x hx hxa
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop a).and
    (hw.eventually (gt_mem_nhds (abs_pos.mpr (show x ≠ 0 from hx))))).exists
  have hc : ContinuousOn angularWidth (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun _ ht => angularWidth_continuous (ha'.trans_le ht.1)
  have hx' : |x| < angularWidth a := by simpa [Metric.mem_ball,Real.dist_eq] using hxa
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hb hc
    (show |x| ∈ Set.Icc (angularWidth b) (angularWidth a) from ⟨hb'.le,hx'.le⟩)
  have hh := (ha t ht.1).2
  rw [he,loss_abs,sq_abs] at hh
  exact hh

theorem loss_of_units {c b : ℝ} (hb : 0 < b)
    (hh : Tendsto (fun t : ℝ≥0 => cubeScale 12 * beta t / cubeScale t) atTop (𝓝 c))
    (hw : Tendsto (fun t : ℝ≥0 => (12:ℝ)^(1/6:ℝ)*spatialWidth t / (t:ℝ)^(2/3:ℝ))
      atTop (𝓝 b)) :
    Tendsto (fun z => loss z / z^2) (𝓝[≠] 0) (𝓝 (c / b^2)) := by
  apply loss_of_angles
  refine (hh.div (hw.pow 2) (by positivity)).congr' ?_
  have hp := regular_loss.pos zero_lt_one le_rfl
  filter_upwards [eventually_gt_atTop 0,beta_div_tendsto.eventually_lt_const hp] with t ht hu
  have ht' := NNReal.coe_pos.mpr ht
  have hc := cubeScale_pos ht
  have h₀ := cubeScale_pos (show (0:ℝ≥0) < 12 by norm_num)
  have ha := angularWidth_pos ht
  have he : ((12:ℝ)^(1/6:ℝ))^2 = cubeScale 12 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num [cubeScale]
  have he' : ((t:ℝ)^(2/3:ℝ))^2 = t * cubeScale t := by
    rw [← Real.rpow_mul_natCast ht'.le,show (2/3:ℝ)*↑(2:ℕ) = 1+1/3 by norm_num,
      Real.rpow_add ht',Real.rpow_one]
    rfl
  simp only [Pi.div_apply,div_pow,mul_pow,he,he']
  rw [← angularWidth_loss ht hu.le,spatialWidth]
  field_simp

/-- The quadratic coefficient of the deterministic loss and the flat
fluctuation coefficient in Theorem 33.1, in terms of the response in §39. -/
theorem loss_coefficient :
    ∃ (V : ℝ≥0) (κ χ a : ℝ), 0 < V ∧ 0 < κ ∧ 0 < χ ∧ 0 < a ∧
      χ = (2*κ)⁻¹ ∧ a^3 = (V:ℝ)^2/(16*χ) ∧
      (∀ ρ, StationarySlopes ρ →
        Tendsto (fun m : ℕ => variance (walk m) (stationaryLaw ρ) / m) atTop (𝓝 (V:ℝ))) ∧
      Tendsto (fun n : ℕ => deriv (deriv (expectedGain V n)) 0 / n) atTop (𝓝 κ) ∧
      Tendsto (fun z => loss z / z^2) (𝓝[≠] 0) (𝓝 χ) ∧ FlatLimit cubeScale a GOE.tracyWidom := by
  obtain ⟨V,κ,a,b,c,hV,hκ,ha,hb,hc,h₀,h₁,h₂,hv,hk,hh,hw,hf,_⟩ := fixed_units
  have hp := NNReal.coe_pos.mpr hV
  refine ⟨V,κ,c/b^2,a,hV,hκ,by positivity,ha,?_,?_,hv,hk,loss_of_units hb hh hw,hf⟩
  · rw [h₁]
    field_simp
    linarith
  rw [h₂,h₁,div_pow,cubeScale_cube]
  norm_num
  field_simp
  ring

end
end KPZ
