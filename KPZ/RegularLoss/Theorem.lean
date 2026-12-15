module

public import KPZ.Brownian.FromLocal
public import KPZ.Encounter.Local
public import KPZ.Response.NestTheorem
public import KPZ.Slabs.Rounding
public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ

open Filter Topology
open scoped NNReal
open Calibration Profiles Drift
noncomputable section

theorem Profiles.cost_limit : CostLimit id squareCost := by
  obtain ⟨ρ,hρ⟩ := stationary_slopes
  obtain ⟨ζ,hζ,hζ',he⟩ := Encounter.local_exchange Response.Coordinates.Shell.meeting
  obtain ⟨_,_,_,hc⟩ := Brownian.canonical_limits hρ hζ hζ' he
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨_,_,_,_,φ,_,hl⟩ := subsequence hρ hk
  obtain ⟨_,_,_,_,_,_,hd,_⟩ := hc hl
  exact ⟨φ,hd⟩

open Slabs

private theorem index_ratio : Tendsto (fun t => (index t:ℝ)/t) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

private theorem angle_ratio :
    Tendsto (fun t => angularWidth t / angularWidth (index t)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' index_ratio tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0,index_large.eventually_gt_atTop 0] with t ht hn
    have hp : 0 < (index t:ℝ≥0) := by positivity
    rw [div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (angularWidth_pos hp),mul_comm _ (t:ℝ)]
    simpa only [spatialWidth,NNReal.coe_natCast] using spatialWidth_mono hp (index_le t)
  filter_upwards [index_large.eventually_gt_atTop 0] with t hn
  have hp : 0 < (index t:ℝ≥0) := by positivity
  exact (div_le_one (angularWidth_pos hp)).mpr (angularWidth_antitone hp (index_le t))

/-- The loss in Theorem 33.1 varies regularly at zero with index two. -/
theorem regular_loss : RegularLoss := by
  apply regularLoss_of_scaled_loss
  intro z _
  let y (t : ℝ≥0) := z * (angularWidth t / angularWidth (index t))
  have hy : Tendsto y atTop (𝓝 z) := by simpa only [mul_one] using angle_ratio.const_mul z
  have hc : Tendsto (fun t => cost (index t) (y t)) atTop (𝓝 (z^2)) :=
    (cost_limit.comp index_large).eval hy
  have hh := hc.mul (factor_limit.div index_ratio one_ne_zero)
  rw [div_one,mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [index_large.eventually (cost_equal (|z|+1)),
    hy.abs.eventually_lt_const (lt_add_one |z|),
    eventually_gt_atTop 0,index_large.eventually_gt_atTop 0] with t he hz ht hn
  have ha := angularWidth_pos (show 0 < (index t:ℝ≥0) by positivity)
  have hy' : angularWidth (index t)*y t = z*angularWidth t := by unfold y; field_simp
  rw [he _ hz.le,hy']
  have hb := beta_pos (index t)
  simp only [Pi.div_apply,factor]
  field_simp

end
end KPZ
