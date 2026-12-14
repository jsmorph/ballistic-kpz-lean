module

public import KPZ.Response.RelativeWidth
public import KPZ.Fields.LossGap

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields

private theorem angle_attained (ha : AngularContraction) {T : ℝ≥0}
    (hT : 0 < T) {x : ℝ} (hx : 0 < x) (hx' : x ≤ angularWidth T) :
    ∃ t : ℝ≥0, T ≤ t ∧ angularWidth t = x := by
  have h := (tendsto_nhdsWithin_iff.mp ha.angular_tendsto).1
  obtain ⟨U,hU,hU'⟩ := ((eventually_ge_atTop T).and (h.eventually (gt_mem_nhds hx))).exists
  have hc : ContinuousOn angularWidth (Set.Icc T U) :=
    fun _ ht => (angularWidth_continuous (hT.trans_le ht.1)).continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hU hc (show x ∈ Set.Icc _ _ from ⟨hU'.le,hx'⟩)
  exact ⟨t,ht.1,he⟩

private theorem loss_ratio {s t : ℝ≥0} {c η : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hc : 0 < c) (hη : 0 < η) (h₁ : beta s / (s:ℝ) ≤ loss 1)
    (h₂ : c * ((t:ℝ)/s)^η * (beta t / spatialWidth t) ≤ beta s / spatialWidth s) :
    c * (angularWidth s / angularWidth t)^(1+η) * loss (angularWidth t) ≤
      loss (angularWidth s) := by
  have ht := hs.trans_le hst
  have h₃ := angularWidth_loss hs h₁
  have h₄ := angularWidth_loss ht ((beta_div_antitone hs hst).trans h₁)
  have hs' := NNReal.coe_pos.mpr hs
  have ht' := NNReal.coe_pos.mpr ht
  have hw := angularWidth_pos hs
  have hw' := angularWidth_pos ht
  have h₅ : angularWidth s / angularWidth t ≤ (t:ℝ)/s := by
    rw [div_le_div_iff₀ hw' hs',mul_comm]
    exact spatialWidth_mono hs hst
  have h₆ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) h₅ hη.le) hc.le)
    (div_nonneg (beta_pos t).le (spatialWidth_pos ht).le)).trans h₂
  rw [← h₃,← h₄,spatialWidth,spatialWidth,mul_div_mul_left _ _ ht'.ne',
    mul_div_mul_left _ _ hs'.ne'] at h₆
  rw [rpow_add (by positivity),rpow_one]
  calc
    _ = c * (angularWidth s / angularWidth t)^η *
        (loss (angularWidth t) / angularWidth t) * angularWidth s := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₆ hw.le).trans_eq (div_mul_cancel₀ _ hw.ne')

private theorem extend_loss_growth {d c η : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hc : 0 < c) (hη : 0 < η)
    (h : ∀ y z : ℝ, 0 < y → y ≤ z → z ≤ d → c*(z/y)^(1+η)*loss y ≤ loss z) :
    SuperlinearLoss := by
  let b := min c 1
  have hb : 0 < b := lt_min hc one_pos
  have hb' : b ≤ c := min_le_left _ _
  have hb₁ : b ≤ 1 := min_le_right _ _
  refine ⟨b*d^(1+η),η,by positivity,hη,?_⟩
  intro y z hy hyz hz
  have hz' := hy.trans_le hyz
  have h₁ := loss_nn hy.le (hyz.trans hz)
  have he : 0 < 1+η := by positivity
  rw [mul_assoc b,← mul_rpow hd.le (by positivity)]
  rcases le_or_gt y d with h₂|h₂
  · let w := min z d
    have hw : y ≤ w := le_min hyz h₂
    have hw' : w ≤ d := min_le_right _ _
    have h₃ : d * (z/y) ≤ w/y := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_min (mul_le_of_le_one_left hz'.le hd')
        (mul_le_of_le_one_right hd.le hz)) hy.le
    apply le_trans _ ((h _ _ hy hw hw').trans (loss_increase (hy.le.trans hw)
      (min_le_left _ _) hz))
    gcongr
  · have h₃ : d * (z/y) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one hy]
      exact (mul_le_of_le_one_right hd.le hz).trans h₂.le
    have h₄ := (mul_le_of_le_one_left (by positivity : 0 ≤ (d*(z/y))^(1+η)) hb₁).trans
      (rpow_le_one (by positivity) h₃ he.le)
    exact (mul_le_of_le_one_left h₁ h₄).trans (loss_increase hy.le hyz hz)

theorem RelativeWidthGrowth.superlinear (h : RelativeWidthGrowth)
    (ha : AngularContraction) : SuperlinearLoss := by
  obtain ⟨c,η,hc,hη,h⟩ := h
  have h₁ := beta_div_tendsto.eventually (gt_mem_nhds (ha.loss_pos one_pos le_rfl))
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (h₁.and h))
  have ht := (hT _ le_rfl).1
  apply extend_loss_growth (angularWidth_pos ht) (angularWidth_le_one ht) hc hη
  intro y z hy hyz hz
  obtain ⟨s,hs,rfl⟩ := angle_attained ha ht (hy.trans_le hyz) hz
  obtain ⟨hp,hq,hr⟩ := hT s hs
  obtain ⟨t,hst,rfl⟩ := angle_attained ha hp hy hyz
  exact loss_ratio hp hst hc hη hq.le (hr t hst)

end Response

end
end KPZ
