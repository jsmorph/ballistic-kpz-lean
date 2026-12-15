module

public import KPZ.TimeDelay.Scale

@[expose] public section

namespace KPZ.TimeDelay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set Calibration Fields Comparison.Endpoint Fields.Contact

variable {α : ℝ}

theorem lower_cube (ha : 0 < α) (ha' : α < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, cubeScale t ≤ C*realScale α t := by
  obtain ⟨c,B,hc,_,_,h⟩ := beta_limits
  refine ⟨2/c,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t ht h₁
  rw [div_mul_eq_mul_div,le_div_iff₀' hc]
  exact ht.1.trans (scale_lower ha ha' h₁).2

theorem amplitude_cube (ha : α ≤ 1/3) {C : ℝ}
    (hc : ∀ t : ℝ≥0, 1 ≤ t → beta t ≤ C*cubeScale t) (i : ℕ) :
    amplitude α i ≤ C*cubeScale (2^i) := by
  induction i with
  | zero => simpa [amplitude] using hc 1 le_rfl
  | succ i ih =>
    rw [amplitude]
    apply max_le _ (hc _ (one_le_pow₀ (by norm_num)))
    calc
      _ ≤ (2:ℝ)^(1/3:ℝ)*(C*cubeScale (2^i)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num) ha)
          ih (amplitude_pos _ _).le (by positivity)
      _ = _ := by
        simp only [cubeScale,NNReal.coe_pow,NNReal.coe_ofNat]
        rw [pow_succ' _ i,mul_rpow (by norm_num) (by positivity)]
        ring

theorem dyadic_control (ha' : α ≤ 1/3) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) := by
  obtain ⟨c,C,hc,hC,hb,h⟩ := beta_limits
  let K := max 1 (C/c)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' := zero_lt_one.trans_le hK
  have he : ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i) := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0) < 2)).eventually h]
      with i hi
    apply (amplitude_cube ha' hb i).trans
    have hx := mul_le_mul (le_max_right 1 (C/c)) hi.1
      (mul_nonneg hc.le (cubeScale_pos (by positivity)).le) hK'.le
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hx
    exact hx
  exact ⟨K,hK,he⟩

theorem span_upper (ha : 0 < α) (ha' : α ≤ 1/3) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ t : ℝ≥0 in atTop, realSpan α t ≤ U*(t:ℝ)^(2/3:ℝ) := by
  obtain ⟨_,C,_,hC,_,h⟩ := beta_limits
  obtain ⟨K,hK,he⟩ := dyadic_control ha'
  have hK' := zero_lt_one.trans_le hK
  have hC' := zero_lt_one.trans_le hC
  refine ⟨2*K*C,by positivity,?_⟩
  filter_upwards [h,comparable_real ha.le (by linarith) hK he] with t ht hh
  rw [mul_assoc (2*K)]
  exact hh.2.2.2.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))

theorem sublinear (ha : 0 < α) (ha' : α < 1/2) :
    Tendsto (fun t : ℝ≥0 => realScale α t / t) atTop (𝓝 (0:ℝ)) ∧
    Tendsto (fun t : ℝ≥0 => realSpan α t / t) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨C,hC,h⟩ := realScale_ratio ha.le ha'.le
  have hu := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlim := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hu).const_div_atTop
    (C*realScale α 1)
  have ht : Tendsto (fun t : ℝ≥0 => realScale α t / t) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero' (Eventually.of_forall fun t => div_nonneg (realScale_pos _ _).le
      t.coe_nonneg) _ hlim
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht' := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht)
    have hh := h 1 t le_rfl ht
    rw [NNReal.coe_one,div_one,div_le_iff₀ (realScale_pos _ _)] at hh
    change _ ≤ C*realScale α 1/(t:ℝ)^(1/2:ℝ)
    rw [div_le_div_iff₀ ht' (by positivity)]
    apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
    rw [show C*(t:ℝ)^(1/2:ℝ)*realScale α 1*(t:ℝ)^(1/2:ℝ) =
      C*realScale α 1*((t:ℝ)^(1/2:ℝ)*(t:ℝ)^(1/2:ℝ)) by ring,
      ← rpow_add ht',show (1/2:ℝ)+1/2=1 by ring,rpow_one]
  have hp : Tendsto (fun t : ℝ≥0 => realScale α t / t) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨ht,(eventually_gt_atTop (0:ℝ≥0)).mono fun t h =>
        div_pos (realScale_pos α t) (NNReal.coe_pos.mpr h)⟩
  have hw := (width_tendsto (fun _ => angular_contraction.loss_pos)).comp hp
  refine ⟨ht,(tendsto_nhdsWithin_iff.mp hw).1.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t h
  simp [realSpan,(NNReal.coe_pos.mpr h).ne']

end
end KPZ.TimeDelay
