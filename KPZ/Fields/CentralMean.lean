module

public import KPZ.Fields.BridgeComparison

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration

variable {s t K : ℝ≥0} {ρ : ℝ}

private theorem small_bridge (hg : BetaGrowth) (M : ℝ) :
    ∃ K : ℝ≥0, 4 ≤ K ∧ ∀ t : ℝ≥0, K ≤ t → M * beta (t/K) ≤ beta t := by
  obtain ⟨c,η,hc,hη,h⟩ := hg
  have ht := ((tendsto_rpow_atTop hη).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)).const_mul_atTop hc
  obtain ⟨K,hK,hM⟩ := ((eventually_ge_atTop 4).and (ht.eventually_ge_atTop M)).exists
  have hK' : 1 ≤ K := le_trans (by norm_num) hK
  have hp := zero_lt_one.trans_le hK'
  refine ⟨K,hK,?_⟩
  intro t ht
  have he := h (t/K) t ((one_le_div hp).mpr ht) (div_le_self (by positivity) hK')
  have ht' := NNReal.coe_pos.mpr (hp.trans_le ht)
  rw [NNReal.coe_div,div_div_eq_mul_div,mul_div_cancel_left₀ _ ht'.ne'] at he
  exact (le_div_iff₀ (beta_pos _)).mp (le_trans hM he)

theorem quarter_bridge (hK : 4 ≤ K) (t : ℝ≥0) : 4*(t/K) ≤ t := by
  have h : 0 < K := lt_of_lt_of_le (by norm_num) hK
  rw [← mul_div_assoc,div_le_iff₀ h,mul_comm]
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem bridge_ratio (ht : 0 < t) (K : ℝ≥0) : (t : ℝ)/↑(t/K) = K := by
  rw [NNReal.coe_div,div_div_eq_mul_div,mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr ht).ne']

private theorem central_angle (ha : AngularContraction) (hρ : 0 < ρ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ s : ℝ≥0, 0 < s → 4*s ≤ t → ∀ x : ℤ, |(x : ℝ)| ≤ 32 * spatialWidth t →
        |(x : ℝ)| ≤ ρ*t/2 ∧
        t * loss (|(x : ℝ)| / ((t : ℝ)-2*s)) ≤ J * beta t := by
  obtain ⟨J,hJ,h⟩ := ha.scale
  have hj := zero_lt_one.trans_le hJ
  have hj' := NNReal.coe_pos.mpr hj
  have hw := (tendsto_nhdsWithin_iff.mp ha.angular_tendsto).1
  refine ⟨J,hj',?_⟩
  filter_upwards [h,hw.eventually (gt_mem_nhds (show 0 < ρ/64 by positivity)),eventually_gt_atTop 0]
    with t h hw ht s hs hst x hx
  have ht' := NNReal.coe_pos.mpr ht
  rw [spatialWidth] at hx
  have h₁ : |(x : ℝ)| ≤ 64*angularWidth t*t/2 := by linarith only [hx]
  refine ⟨by linarith only [h₁,mul_le_mul_of_nonneg_right hw.le ht'.le],?_⟩
  have h₂ := (bridge_angle hs hst (mul_pos (by norm_num) (angularWidth_pos ht)) h₁).trans h
  have h₃ := div_nonneg (abs_nonneg (x : ℝ)) (bridge_base_pos hs hst).le
  have hr := div_pos ht hj
  have h₄ := (loss_mono ⟨h₃,h₂.trans (angularWidth_le_one hr)⟩
    (width_mem (beta_div_pos hr).le) h₂).trans (loss_width_le (beta_div_pos hr).le)
  rw [NNReal.coe_div] at h₄
  apply (mul_le_mul_of_nonneg_left h₄ ht'.le).trans
  calc
    _ = J * beta (t/J) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (beta_mono hr (div_le_self ht.le hJ)) hj'.le

theorem central_step (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth) :
    ∃ K : ℝ≥0, 4 ≤ K ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ R : ℝ, H ≤ R →
      CentralMean (t/K) R → CentralMean t R := by
  obtain ⟨C,D,κ,ρ,hC,hD,hκ,hρ,_,h⟩ := bridge_comparison ha hc
  obtain ⟨M,hM,hb⟩ := bridge_probability hc ha
  obtain ⟨K,hK,hk⟩ := small_bridge hg (4*D*M)
  obtain ⟨J,hJ,hj⟩ := central_angle ha hρ
  have hK' : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have ht : Tendsto (fun t : ℝ≥0 => t/K) atTop atTop :=
    tendsto_id.atTop_div_const hK'
  let H := 1 + 4*(J + D*C*(K : ℝ)^κ)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,H,hH,?_⟩
  filter_upwards [h,hj,ht.eventually hb,eventually_ge_atTop K]
    with t h hj hb ht R hR hm x hx
  have ht' := hK'.trans_le ht
  have hs := div_pos ht' hK'
  have hd := quarter_bridge hK t
  have hR' := hH.trans hR
  have hR₀ := zero_lt_one.trans_le hR'
  have h₀ := beta_pos (t/K)
  have h₁ := beta_pos t
  obtain ⟨hx',hj⟩ := hj _ hs hd x hx
  have hh := h _ hs hd _ (by positivity) (hb R hR' hm) x hx'
  rw [bridge_ratio ht'] at hh
  have h₂ := mul_le_mul_of_nonneg_left (hk t ht) hR₀.le
  have h₃ := mul_le_mul_of_nonneg_right hR h₁.le
  unfold H at h₃
  linarith only [hh,hj,h₂,h₃,h₁,mul_pos hR₀ h₁]

theorem central_mean (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℝ≥0, CentralMean t D := by
  obtain ⟨K,hK,H,hH,h⟩ := central_step ha hc hg
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let R := max H (speed*↑(T+1))
  have hR : H ≤ R := le_max_left _ _
  have hK' : 1 < K := lt_of_lt_of_le (by norm_num) hK
  have h₀ : ∀ t : ℝ≥0, t ≤ T+1 → CentralMean t R := by
    intro t ht x _
    exact (B_upper t x).trans ((mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
      speed_pos.le).trans ((le_max_right H _).trans
        (le_mul_of_one_le_right (zero_le_one.trans (hH.trans hR)) (beta_one_le t))))
  have h₁ (n : ℕ) : ∀ t : ℝ≥0, t ≤ (T+1)*K^n → CentralMean t R := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      intro t ht
      rcases le_total t (T+1) with hlt|hge
      · exact h₀ _ hlt
      rw [pow_succ,← mul_assoc] at ht
      apply hT t (by exact le_trans (by simp : T ≤ T+1) hge) R hR
      exact ih _ ((div_le_iff₀ (zero_lt_one.trans hK')).mpr ht)
  refine ⟨R,hH.trans hR,?_⟩
  intro t
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t hK'
  exact h₁ n _ (hn.le.trans (le_mul_of_one_le_left (by positivity) (by simp)))

theorem near_mean (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth) :
    NearMean := by
  obtain ⟨D,hD,h⟩ := central_mean ha hc hg
  exact ⟨D,zero_lt_one.trans_le hD,Eventually.of_forall h⟩

theorem local_of_growth (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth)
    {q : ℝ} (hq : q < 1) : LocalKernel q :=
  local_of_centered hg ha (near_mean ha hc hg) hc hq

end
end KPZ.Fields
