module

public import KPZ.Support.Contact

@[expose] public section

namespace KPZ

open Filter Set Topology Asymptotics
noncomputable section

theorem profile_differentiable_iff {b : ℝ} (hb : |b| < 1) :
    DifferentiableAt ℝ profile b ↔ slopePlus b = slopeMinus b := by
  constructor
  · intro h
    have hd := h.hasDerivAt
    exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).trans
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)).symm
  · intro h
    have hr := (profile_right hb).Ici_of_Ioi
    rw [h] at hr
    exact (((profile_left hb).Iic_of_Iio.union hr).hasDerivAt
      (by rw [Iic_union_Ici]; exact univ_mem)).differentiableAt

theorem profile_deriv_zero : deriv profile 0 = 0 := by
  have h : IsLocalMax profile 0 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    simpa [profile_zero] using profile_upper (abs_le.mpr hx)
  exact h.deriv_eq_zero

theorem dual_strict_of_differentiable (h : DifferentiableAt ℝ profile 0) {p : ℝ} (hp : p ≠ 0) :
    speed < dual p := by
  by_contra! he
  have hm : IsLocalMax (fun x => profile x + p*x) 0 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    simpa [profile_zero] using (le_dual p (abs_le.mpr hx)).trans he
  have hu := hm.hasDerivAt_eq_zero (h.hasDerivAt.add ((hasDerivAt_id' _).const_mul p))
  exact hp (by simpa [profile_deriv_zero] using hu)

theorem profile_deriv_continuous (hd : ∀ b : ℝ, |b| < 1 → DifferentiableAt ℝ profile b) :
    ContinuousOn (deriv profile) (Ioo (-1) 1) := by
  intro b hb
  have hx := abs_lt.mpr hb
  have ht := (hd b hx).hasDerivAt.tendsto_slope
  have hc (x : ℝ) (h : b ≠ x) : ContinuousAt (slope profile x) b := by
    rw [show slope profile x = (fun y => (profile y - profile x) / (y-x)) by
      funext y; rw [slope_def_field]]
    exact ((profile_continuousAt hx).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h)
  apply tendsto_order.mpr
  constructor
  · intro c h
    have hp := (ht.mono_left (nhdsGT_le_nhdsNE b)).eventually (lt_mem_nhds h)
    obtain ⟨x,hx,hbx,hx'⟩ := (hp.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb.1 hb.2))))).exists
    have hbx' : b < x := hbx
    rw [slope_comm] at hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hbx'),
      ((hc x hbx'.ne).continuousWithinAt.tendsto.eventually (lt_mem_nhds hx))] with z hz hzx hc'
    rw [slope_comm] at hc'
    exact hc'.trans_le (profile_concave.slope_le_deriv (Ioo_subset_Icc_self hz)
      (Ioo_subset_Icc_self hx') hzx (hd z (abs_lt.mpr hz)))
  · intro c h
    have hp := (ht.mono_left (nhdsLT_le_nhdsNE b)).eventually (gt_mem_nhds h)
    obtain ⟨x,hx,hxb,hx'⟩ := (hp.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb.1 hb.2))))).exists
    have hxb' : x < b := hxb
    rw [slope_comm] at hx
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxb'),
      ((hc x hxb'.ne').continuousWithinAt.tendsto.eventually (gt_mem_nhds hx))] with z hz hxz hc'
    exact (profile_concave.deriv_le_slope (Ioo_subset_Icc_self hx')
      (Ioo_subset_Icc_self hz) hxz (hd z (abs_lt.mpr hz))).trans_lt hc'

theorem differentiability_of_no_corner (h : ∀ b : ℝ, |b| < 1 → slopePlus b = slopeMinus b) :
    ContDiffOn ℝ 1 profile (Ioo (-1) 1) ∧ ∀ p : ℝ, p ≠ 0 → speed < dual p := by
  have hd : ∀ b : ℝ, |b| < 1 → DifferentiableAt ℝ profile b :=
    fun b hb => (profile_differentiable_iff hb).mpr (h b hb)
  refine ⟨?_,fun _ => dual_strict_of_differentiable (hd _ (by norm_num))⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo,contDiffOn_zero]
  exact ⟨fun x hx => (hd _ (abs_lt.mpr hx)).differentiableWithinAt,
    by simp,profile_deriv_continuous hd⟩

end
end KPZ
