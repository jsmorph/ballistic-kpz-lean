module

public import KPZ.Fields.BridgeSequence

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {s t : ℝ≥0} {r κ : ℝ}

private theorem small_exponent (hr' : r < 1) :
    ∃ κ : ℝ, 0 < κ ∧ r * 2^κ < 1 := by
  have h : ContinuousAt (fun x : ℝ => r * 2^x) 0 := by fun_prop (disch := norm_num)
  have hh : (fun x : ℝ => r * 2^x) 0 < 1 := by simpa
  obtain ⟨κ,hκ,h⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from eventually_mem_nhdsWithin).and
    ((h.tendsto.eventually (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨κ,hκ,h⟩

private theorem beta_panel (ht : 0 < t) (hst : 4*s ≤ t) {n : ℕ}
    (hh : beta (dyadic t n) / (dyadic t n : ℝ) ≤ 2 * r^n * (beta t / (t : ℝ))) :
    beta (bridgeTime s t n) ≤ 2^n * (2*r^n) * beta t := by
  have ht' := NNReal.coe_pos.mpr ht
  apply (beta_mono (ht.trans_le (bridge_time_ge hst n)) (bridge_time_le hst n)).trans
  apply ((div_le_iff₀ (NNReal.coe_pos.mpr (ht.trans_le (le_dyadic t n)))).mp hh).trans_eq
  rw [dyadic_real]
  field_simp

private theorem ratio_panel (hs : 0 < s) (hst : 4*s ≤ t) (hκ : 0 < κ) (n : ℕ) :
    ((bridgeTime s t n : ℝ)/s)^κ ≤ ((2 : ℝ)^κ)^n * ((t : ℝ)/s)^κ := by
  apply le_trans (rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (bridge_time_le hst n))
      (NNReal.coe_pos.mpr hs).le) hκ.le)
  rw [dyadic_real,mul_div_assoc,mul_rpow (by positivity) (by positivity),
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n : ℝ),rpow_mul_natCast (by norm_num)]

theorem bridge_decay (ha : AngularContraction) :
    ∃ κ r : ℝ, 0 < κ ∧ 1/2 ≤ r ∧ r < 1 ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ s : ℝ≥0, 0 < s → 4*s ≤ t → ∀ n : ℕ,
        beta (bridgeTime s t n) * ((bridgeTime s t n : ℝ)/s)^κ ≤
          2 * beta t * ((t : ℝ)/s)^κ * r^n * 2^n := by
  obtain ⟨r,hr,hr',h⟩ := ha.geometric
  obtain ⟨κ,hκ,hκ'⟩ := small_exponent hr'
  refine ⟨κ,max (1/2) (r*2^κ),hκ,le_max_left _ _,max_lt (by norm_num) hκ',?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t h ht s hs hst n
  have hb := beta_pos t
  apply (mul_le_mul (beta_panel ht hst (h n).2) (ratio_panel hs hst hκ n)
    (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_max_right _ (r*2^κ)) n) (by positivity))
    (by positivity))
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem normalize_bridge {a b U A P ε B C : ℝ} {n : ℕ}
    (hC : 0 < C) (hA : 0 ≤ A) (hr : 1/2 ≤ r) (hP : 0 < P)
    (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (h : (1-ε)*a ≤ b/2 + A + C*B/ε^P)
    (hB : B ≤ 2*U*r^n*2^n) :
    (1-ε)*(a/2^n) ≤ b/2^(n+1) + (A+2*C*U)*r^n/ε^P := by
  have hr' : 0 < r := by linarith
  have hh : ε^P ≤ r^n * 2^n := by
    rw [← mul_pow]
    exact (rpow_le_one hε.le (by linarith) hP.le).trans
      (one_le_pow₀ (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left hh hA
  have h₂ := mul_le_mul_of_nonneg_left hB hC.le
  have h₃ := mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hε P).le
  rw [add_mul,div_mul_cancel₀ _ (rpow_pos_of_pos hε P).ne'] at h₃
  rw [pow_succ]
  field_simp
  linarith only [h₁,h₂,h₃]

end
end KPZ.Fields
