module

public import KPZ.Calibration.Laplace
public import RMTFoundations.TracyWidom.TW1SharpRightTail

@[expose] public section

namespace KPZ.GOE

open MeasureTheory Filter Topology Real RMTFoundations.AiryKernel RMTFoundations.TracyWidom
noncomputable section

theorem fredholm_log_tail :
    Tendsto (fun x : ℝ => log (1-TW1R x) / (x * √x)) atTop (𝓝 (-(2/3))) := by
  let f := fun x : ℝ => exp (-(2/3) * x^(3/2:ℝ)) / (4 * √π * x^(3/4:ℝ))
  have hr : Tendsto (fun x => (1-TW1R x)/f x) atTop (𝓝 1) :=
    TW1_rightTail_ratio_tendsto_one
  have ht : Tendsto (fun x : ℝ => x * √x) atTop atTop :=
    tendsto_atTop_mono' _ (f₁ := id) (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact le_mul_of_one_le_right (by linarith : 0 ≤ x)
        (by simpa using sqrt_le_sqrt hx)) tendsto_id
  have h₁ := (hr.log one_ne_zero).div_atTop ht
  have h₂ := ht.const_div_atTop (log (4*√π))
  have h₃ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.div_atTop
    tendsto_sqrt_atTop).const_mul (3/4)
  have h := ((h₁.add_const (-(2/3))).sub h₂).sub h₃
  rw [zero_add,sub_zero,mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,hr.eventually (lt_mem_nhds zero_lt_one)] with x hx hu
  have hf : 0 < f x := by unfold f; positivity
  have hp := (div_pos_iff_of_pos_right hf).mp hu
  dsimp only [id]
  rw [log_div hp.ne' hf.ne']
  unfold f
  rw [log_div (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_rpow hx,show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add hx,rpow_one,← sqrt_eq_rpow]
  field_simp
  ring

theorem right_tail {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ x, ν.real (Set.Iic x) = TW1R x) : GOERightTail ν := by
  apply fredholm_log_tail.congr
  intro x
  rw [← h x,← probReal_compl_eq_one_sub measurableSet_Iic,Set.compl_Iic]

end
end KPZ.GOE
