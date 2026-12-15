module

public import KPZ.Geodesics.Laws.Theorem
public import KPZ.Fields.Interpolated

@[expose] public section

namespace KPZ.Intrinsic

open Filter Real Calibration Fields Fields.Contact Geodesics
open scoped NNReal
noncomputable section

variable {α K : ℝ}

theorem interpolation (hα : 0 ≤ α) (hα' : α ≤ 1) (hK : 1 ≤ K)
    (hd : ∀ᶠ i : ℕ in atTop, amplitude α i ≤ K*beta (2^i)) :
    Scales (spanScale α) (scale α) (2*K) ∧
    ∀ᶠ n : ℕ in atTop, scale α n ≤ 2*K*beta n := by
  have h := comparable_scale hα hα' hd
  have hk : 1 ≤ 2*K := by linarith
  refine ⟨⟨hk,?_⟩,h.mono fun _ hn => hn.2⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hh hn
  have hs := scale_pos α n
  have hb := beta_pos n
  have he : beta n ≤ 2*K*scale α n :=
    hh.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) hs.le)
  refine ⟨⟨hn,mul_pos (by positivity) (width_pos (by positivity)),hs,?_,he⟩,?_⟩
  · simpa only [spanScale,spatialWidth,angularWidth,NNReal.coe_natCast] using
      span_le hn hs hb hk hh.2
  · simpa only [spanScale,spatialWidth,angularWidth,NNReal.coe_natCast] using
      span_le hn hb hs hk he

theorem amplitude_mono_exponent {a : ℝ} (h : α ≤ a) (i : ℕ) : amplitude α i ≤ amplitude a i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [amplitude,amplitude]
    exact max_le_max (mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num) h) ih
      (amplitude_pos _ _).le (by positivity)) le_rfl

/-- Theorem 19.4 at the log-interpolated scales of §18. -/
theorem field_limit : ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ ∀ α : ℝ, 0 < α → α ≤ a →
    Laws.Result (spanScale α) (scale α) (fun n => Free.flat n (scale α n)) := by
  obtain ⟨a,K,ha,ha',hK,h⟩ := envelope_bound
  refine ⟨a,ha,ha',fun α hα he => ?_⟩
  obtain ⟨hw,hs⟩ := interpolation hα.le (by linarith) hK
    (h.mono fun i hi => (amplitude_mono_exponent he i).trans hi)
  exact Laws.comparable hw hs

end
end KPZ.Intrinsic
