module

public import KPZ.Response.ShellBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

variable {r : ℝ≥0} {u ε B A : ℝ} {i j : ℤ}

theorem sites_difference (hi : NearZero r B i) (hj : NearZero r B j) :
    |(j:ℝ)-i| ≤ 2*B*spatialWidth r := by
  unfold NearZero at hi hj
  linarith only [hi,hj,abs_sub (j:ℝ) i]

theorem angle_le (B : ℝ) (hu : 0 < u) :
    ∀ᶠ r : ℝ≥0 in atTop, B*spatialWidth r ≤ u*r := by
  filter_upwards [Range.estimates.window.angle_small B hu] with r h
  rw [spatialWidth]
  linarith only [mul_le_mul_of_nonneg_right h r.coe_nonneg]

theorem beta_le (A : ℝ) (hu : 0 < u) :
    ∀ᶠ r : ℝ≥0 in atTop, A*beta r ≤ u*r := by
  have h := beta_div_tendsto.const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hu),eventually_gt_atTop 0] with r hr ht
  rw [← mul_div_assoc,div_lt_iff₀ (NNReal.coe_pos.mpr ht)] at hr
  exact hr.le

theorem duration_ge (hu : 0 < u) : ∀ᶠ r : ℝ≥0 in atTop, 1 ≤ u*r :=
  ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hu).eventually_ge_atTop _

theorem compact_cost (hB : 0 < B) (hu : 0 < u) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ≥0 in atTop, ∀ ⦃i j⦄,
      NearZero r B i → NearZero r B j → ∀ ⦃s : ℝ⦄, u*r ≤ s →
      |(j:ℝ)-i| ≤ s/4 ∧ bill (1/2) s ((j:ℝ)-i) ≤ A*beta r := by
  let v := 2*B/u
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨L,hL,hl⟩ := Range.estimates.window.loss_multiple hv
  refine ⟨u*L,by positivity,?_⟩
  filter_upwards [hl,Range.estimates.window.angle_small v
    (by norm_num : (0:ℝ) < 1/4),eventually_gt_atTop 0] with r h hh hr i j hi hj s hs
  have ht := NNReal.coe_pos.mpr hr
  have hz := mul_pos hu ht
  have hw : 2*B*spatialWidth r = u*r*(v*angularWidth r) := by
    unfold v spatialWidth
    field_simp
  have h₀ := (sites_difference hi hj).trans_eq hw
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left hh hz.le)
  refine ⟨by linarith only [hs,h₁],(cone_half.bill_decreasing hz hs _).trans ?_⟩
  have h₂ := mul_pos hv (angularWidth_pos hr)
  refine (cone_half.bill_mono hz.le (h₀.trans (le_abs_self _))).trans ?_
  rw [bill,mul_div_cancel_left₀ _ hz.ne',Comparison.Shape.inside (show |v*angularWidth r| ≤ 1/2 by
    rw [abs_of_pos h₂]; linarith only [hh])]
  refine (mul_le_mul_of_nonneg_left h hz.le).trans_eq ?_
  field_simp

theorem fast_cost (A : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ᶠ r : ℝ≥0 in atTop,
      ∀ ⦃x : ℝ⦄, ε*spatialWidth r ≤ |x| → A*beta r ≤ bill (1/2) (u*r) x := by
  obtain ⟨c,η,hc,hη,h⟩ := superlinear_loss
  have ht := (tendsto_rpow_atTop hη).const_mul_atTop (mul_pos hε hc)
  obtain ⟨K,hK,h₀,h₁⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop ε).and (ht.eventually_ge_atTop A))).exists
  have hp := zero_lt_one.trans_le hK
  let u := ε/K
  have hu : 0 < u := div_pos hε hp
  refine ⟨u,hu,(div_le_one hp).mpr h₀,?_⟩
  have hl := Range.estimates.window.loss_pos zero_lt_one le_rfl
  filter_upwards [Range.estimates.window.angle_small K (by norm_num : (0:ℝ) < 1/2),
    beta_div_tendsto.eventually (gt_mem_nhds hl),eventually_gt_atTop 0] with r he hr hr' x hx
  have hz := mul_pos hu (NNReal.coe_pos.mpr hr')
  have hw := angularWidth_pos hr'
  have h₂ := h _ _ hw (le_mul_of_one_le_left hw.le hK) (he.trans (by norm_num))
  rw [mul_div_cancel_right₀ _ hw.ne',rpow_add hp,rpow_one] at h₂
  have h₃ : u*r*(K*angularWidth r) = ε*spatialWidth r := by
    unfold u spatialWidth
    field_simp
  have h₄ := mul_le_mul_of_nonneg_right h₁ (beta_pos r).le
  refine h₄.trans (le_trans ?_ (cone_half.bill_mono hz.le
    (show |u*r*(K*angularWidth r)| ≤ |x| by
      rw [abs_of_pos (mul_pos hz (mul_pos hp hw)),h₃]; exact hx)))
  rw [bill,mul_div_cancel_left₀ _ hz.ne',
    Comparison.Shape.inside (show |K*angularWidth r| ≤ 1/2 by rwa [abs_of_pos (mul_pos hp hw)])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hz.le)
  change ε*c*K^η*beta r ≤ _
  rw [← angularWidth_loss hr' hr.le]
  unfold u
  field_simp
  exact le_rfl

end Shell

end Coordinates

end Response

end
end KPZ
