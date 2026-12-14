module

public import KPZ.Fields.CentralMean

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

private theorem bridge_scale (hw : WindowTail) :
    ∃ K : ℝ≥0, 4 ≤ K ∧ ∀ t : ℝ≥0, 0 < t → ∀ x : ℤ, |(x : ℝ)/t| ≤ 1/2 →
      t * loss (|(x : ℝ)| / ((t : ℝ)-2*↑(t/K))) ≤ (1+1/64) * shapeCost t 0 x := by
  obtain ⟨A,hA,h⟩ := hw.doubling
  let δ := min 1 (1/64/A)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδ'' : δ*A ≤ 1/64 := (le_div_iff₀ hA).mp (min_le_right _ _)
  let K : ℝ≥0 := ⟨4/δ,by positivity⟩
  have hK : 4 ≤ K := by
    rw [← NNReal.coe_le_coe,NNReal.coe_ofNat]
    exact le_div_self (by norm_num) hδ hδ'
  refine ⟨K,hK,?_⟩
  intro t ht x hx
  have ht' := NNReal.coe_pos.mpr ht
  have hst := quarter_bridge hK t
  have hs := div_pos ht (lt_of_lt_of_le (by norm_num) hK)
  have hp := bridge_base_pos hs hst
  rw [shapeCost,Int.cast_zero,sub_zero,← loss_abs ((x : ℝ)/t),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ht'.le
  rcases eq_or_ne x 0 with hx₀|hx₀
  · simp [hx₀,loss_zero]
  have hr : 0 < |(x : ℝ)/t| := abs_pos.mpr (div_ne_zero (by exact_mod_cast hx₀) ht'.ne')
  refine loss_scale h hr hx ?_ hδ hδ' hδ''
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hp.le),abs_div,abs_of_pos ht',
    ← mul_div_assoc,div_le_div_iff₀ hp ht']
  have he : 2*↑(t/K) ≤ δ*((t : ℝ)-2*↑(t/K)) := by
    rw [NNReal.coe_div,show (K : ℝ) = 4/δ from rfl,div_div_eq_mul_div]
    have hh := mul_le_mul_of_nonneg_left hδ' (mul_nonneg ht'.le hδ.le)
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (x : ℝ))]

theorem BridgeComparison.local_upper (h : BridgeComparison) (ha : AngularContraction)
    (hc : CenteredTail) (hm : NearMean) (hw : WindowTail) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |(x : ℝ)/t| ≤ ρ → B t x ≤ (17/16)*shapeCost t 0 x + K*beta t := by
  obtain ⟨C,D,κ,ρ,hC,hD,_,hρ,hρ',h⟩ := h
  obtain ⟨R,hR,hm⟩ := hm
  obtain ⟨M,hM,hb⟩ := bridge_probability hc ha
  obtain ⟨K,hK,hk⟩ := bridge_scale hw
  have hK' : 1 ≤ K := le_trans (by norm_num) hK
  have hK₀ := zero_lt_one.trans_le hK'
  have ht : Tendsto (fun t : ℝ≥0 => t/K) atTop atTop :=
    tendsto_id.atTop_div_const hK₀
  let L := D * (M*(1+R) + C*(K : ℝ)^κ)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*L,ρ/2,by positivity,by positivity,by linarith,?_⟩
  filter_upwards [h,ht.eventually hb,ht.eventually hm,eventually_gt_atTop 0]
    with t h hb hm ht x hx
  have hs := div_pos ht hK₀
  have hst := quarter_bridge hK t
  have ht' := NNReal.coe_pos.mpr ht
  have hb' := beta_pos (t/K)
  have hh : CentralMean (t/K) (1+R) := fun z hz => (hm z hz).trans
    (mul_le_mul_of_nonneg_right (by linarith) hb'.le)
  have hv := hx.trans (show ρ/2 ≤ 1/2 by linarith)
  have hn := shapeCost_nonneg (t := t) (x := 0) (y := x)
    (by simpa using hv.trans (by norm_num : (1/2 : ℝ) ≤ 1))
  rw [abs_div,abs_of_pos ht',div_le_iff₀ ht'] at hx
  have he := h _ hs hst _ (by positivity) (hb (1+R) (by linarith) hh) x (by linarith)
  rw [bridge_ratio ht] at he
  have h₁ : D*(M*(1+R)*beta (t/K)+C*beta t*(K : ℝ)^κ) ≤ L*beta t := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_left (beta_mono hs (div_le_self ht.le hK'))
      (show 0 ≤ D*(M*(1+R)) by positivity)]
  linarith only [he,h₁,hk t ht x hv,hn,mul_pos hL (beta_pos t)]

variable {ρ : ℝ}

theorem WindowTail.small_direction (hw : WindowTail) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x : ℝ)/t| ≤ 1 →
      shapeCost t 0 x < (t : ℝ)^(3/4 : ℝ) → |(x : ℝ)/t| ≤ ρ := by
  have hp := hw.loss_pos hρ hρ'
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [h.eventually_ge_atTop (1/loss ρ),eventually_gt_atTop 0] with t ht ht' x hx hs
  have hp' := NNReal.coe_pos.mpr ht'
  have he : 1 ≤ (t : ℝ)^(1/4 : ℝ)*loss ρ := (div_le_iff₀ hp).mp ht
  have hh := mul_le_mul_of_nonneg_left he (rpow_pos_of_pos hp' (3/4)).le
  rw [mul_one,← mul_assoc,← rpow_add hp',show (3/4 : ℝ)+1/4=1 by norm_num,rpow_one] at hh
  by_contra! h'
  have hl := loss_mono ⟨hρ.le,hρ'⟩ ⟨abs_nonneg _,hx⟩ h'.le
  rw [loss_abs] at hl
  rw [shapeCost,Int.cast_zero,sub_zero] at hs
  exact hs.not_ge (hh.trans (mul_le_mul_of_nonneg_left hl hp'.le))

theorem BridgeComparison.relative (h : BridgeComparison) (ha : AngularContraction)
    (hc : CenteredTail) (hm : NearMean) (hw : WindowTail) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ,
      |((x : ℝ)-↑(0 : ℤ))/t| ≤ 1/2 → shapeCost t 0 x < (t : ℝ)^(3/4 : ℝ) →
      |B t x - shapeCost t 0 x| ≤ shapeCost t 0 x / 16 + K*beta t := by
  obtain ⟨D,ρ,hD,hρ,hρ',hh⟩ := h.local_upper ha hc hm hw
  have hq : (1/2 : ℝ) < 1 := by norm_num
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [hh,hw.small_direction hρ (by linarith),mean_lower hq,eventually_gt_atTop 0]
    with t h hs hl ht x hx hx'
  rw [Int.cast_zero,sub_zero] at hx
  have hu := h x (hs x (by linarith) hx')
  have hp := NNReal.coe_pos.mpr ht
  have hn := mul_nonneg hp.le (loss_nonneg (hx.trans hq.le))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
  have he := hl x hx
  have he' : exp (-(reachRate (1/2)/2)*(t : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) hp.le)
  rw [shapeCost,Int.cast_zero,sub_zero] at hu ⊢
  rw [abs_le]
  constructor <;> linarith only [hu,he,he',hn,beta_one_le t,mul_pos hD (beta_pos t)]

theorem CenteredTail.point (h : CenteredTail) (ha : AngularContraction)
    (hw : WindowTail) (hm : NearMean) : PointTail := by
  obtain ⟨K,hK,hk⟩ := (bridge_comparison ha h).relative ha h hm hw
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := h.relative
  let D := 32*C + 2*K
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,p,δ,hD,hp,hδ,?_⟩
  filter_upwards [h,hk,eventually_gt_atTop 0] with t h hk ht u hu hu' x
  have hp' := NNReal.coe_pos.mpr ht
  have hb := beta_pos t
  by_cases hv : |(x : ℝ)| ≤ t/2
  · have hc := h _ hu hu' _ hv (1/32) (by norm_num) (by norm_num)
    apply le_trans _ (hc.trans (mul_le_mul_of_nonneg_right (show C ≤ D by unfold D; linarith)
      (exp_pos _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw'
    by_contra he
    have hh := le_of_not_gt (show ¬1/32 * B t x + C * beta t * u^p / (1/32) <
        |Q0 t 0 x ω - B t x| from he)
    apply hw'
    intro hz hs
    have h₀ := hk x hz hs
    have hn := shapeCost_nonneg (hz.trans (by norm_num))
    have he' := mul_le_mul_of_nonneg_left (one_le_rpow hu hp.le) (mul_pos hK hb).le
    unfold D
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp h₀,hn,he',mul_pos hK hb]
  · have he : {ω | ¬NearTest t 0 x (D*beta t*u^p) ω} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hn
      apply hn
      intro hz
      rw [Int.cast_zero,sub_zero,abs_div,abs_of_pos hp',div_le_iff₀ hp'] at hz
      exact (hv (by linarith)).elim
    rw [he,measureReal_empty]
    positivity

theorem local_of_centered (hg : BetaGrowth) (ha : AngularContraction)
    (hm : NearMean) (hc : CenteredTail) {q : ℝ} (hq : q < 1) : LocalKernel q := by
  have hw := ((hc.near ha hm).fan hg).window hg
  exact local_kernel hw (hc.point ha hw hm) hq

theorem local_of_growth (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth)
    {q : ℝ} (hq : q < 1) : LocalKernel q :=
  local_of_centered hg ha (near_mean ha hc hg) hc hq

end
end KPZ.Fields
