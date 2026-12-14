module

public import KPZ.Fields.Point
public import KPZ.MeshUpper
public import KPZ.Calibration.KernelScale

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {t : ℝ≥0} {q : ℝ} {x : ℤ}

theorem mean_lower_bound (ht : 0 < t) (hq : q < 1) (hx : |(x : ℝ)| ≤ q*t) :
    t*loss ((x : ℝ)/t) - speed/(1-q)*t * exp (-(reachRate q)*t) ≤ B t x := by
  let b := (x : ℝ)/(t : ℝ)
  let m := slopePlus b
  let M := speed/(1-q)
  let F := {ω | passageScore 0 x ω = ⊥}
  have hp := NNReal.coe_pos.mpr ht
  have hb : |b| ≤ q := by rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hb' := hb.trans_lt hq
  have hm : |m| ≤ M := Penalty.slopePlus_bound hq hb
  have hM := (abs_nonneg m).trans hm
  have hx' : |(x : ℝ)| ≤ t :=
    hx.trans ((mul_le_mul_of_nonneg_right hq.le hp.le).trans_eq (one_mul _))
  have hF : MeasurableSet F := measurable_unreachable _ _
  have hi : (∫ ω, score0 0 x ω + -m*x ∂clocks t) ≤
      ∫ ω, tilted (-m) 0 ω + F.indicator (fun _ => M*t) ω ∂clocks t := by
    apply integral_mono_ae ((score0_integrable _ _ _).add (integrable_const _))
      ((tilted_integrable _ _ _).add ((integrable_const _).indicator hF))
    filter_upwards [finite_depth t] with ω hd
    simp only [Pi.add_apply]
    cases h : passageScore 0 x ω using WithBot.recBotCoe with
    | bot =>
      rw [Set.indicator_of_mem (show ω ∈ F from h),score0,h]
      simp only [WithBot.unbotD_bot,Nat.cast_zero,zero_add]
      apply le_add_of_nonneg_of_le ((hd 0).tilted_nonneg _) ((le_abs_self _).trans _)
      rw [abs_mul,abs_neg]
      exact mul_le_mul hm hx' (abs_nonneg _) hM
    | coe k =>
      have hω : ω ∉ F := by simp [F,h]
      rw [Set.indicator_of_notMem hω,add_zero,score0_eq h]
      simpa using tilted_from_score (-m) (hd 0) h
  rw [integral_add (score0_integrable _ _ _) (integrable_const _),
    integral_add (tilted_integrable _ _ _) ((integrable_const _).indicator hF),
    score0_mean,sub_zero,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ hF,smul_eq_mul] at hi
  have hF' : (clocks t).real F ≤ exp (-(reachRate q)*t) :=
    inaccessible_le ht hq (by simpa using hx)
  have hs := tiltMean_support (m := m) hb' ⟨le_rfl,slope_order hb'⟩ t
  unfold tiltMean at hs
  have he : b*t = (x : ℝ) := div_mul_cancel₀ _ hp.ne'
  change t*(speed - profile b) - M*t * exp (-(reachRate q)*t) ≤ _
  linarith only [hi,hs,congrArg (fun r => m*r) he,
    mul_le_mul_of_nonneg_right hF' (mul_nonneg hM hp.le)]

theorem linear_exp_decay (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ≥0 in atTop, (a*t+b)*exp (-c*t) ≤ exp (-(c/2)*t) := by
  have h (s : ℝ) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ (half_pos hc)).comp
    (NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := ℝ≥0)))
  have h' := ((h 1).const_mul a).add ((h 0).const_mul b)
  simp only [Function.comp_def,id_eq,rpow_one,rpow_zero,one_mul,mul_zero,zero_add] at h'
  filter_upwards [h'.eventually (gt_mem_nhds zero_lt_one)] with t ht
  rw [show -c*(t : ℝ) = -(c/2)*t + -(c/2)*t by ring,exp_add,← mul_assoc]
  apply mul_le_of_le_one_left (exp_pos _).le
  linarith only [ht]

theorem mean_lower (hq : q < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x : ℝ)| ≤ q*t →
      t*loss ((x : ℝ)/t) - exp (-(reachRate q/2)*t) ≤ B t x := by
  filter_upwards [linear_exp_decay (speed/(1-q)) 0 (reachRate_pos hq),eventually_gt_atTop 0]
    with t hd ht x hx
  rw [add_zero] at hd
  exact (sub_le_sub_left hd _).trans (mean_lower_bound ht hq hx)

theorem mean_linear (hq : q < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x : ℝ)| ≤ q*t →
      |(x : ℝ)| / spatialWidth t - 1 ≤ B t x / beta t := by
  filter_upwards [mean_lower hq,eventually_gt_atTop 0] with t h ht x hx
  have hp := NNReal.coe_pos.mpr ht
  have hb := zero_lt_one.trans_le (beta_one_le t)
  rcases le_or_gt (|(x : ℝ)| / spatialWidth t) 1 with hu|hu
  · exact (sub_nonpos.mpr hu).trans (div_nonneg (B_nonneg _ _) hb.le)
  have hz : |(x : ℝ)/(t : ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hx.trans (mul_le_mul_of_nonneg_right hq.le hp.le)
  have hd : |(x : ℝ)| / spatialWidth t * spatialWidth t ≤ |(x : ℝ)/(t : ℝ)| * t := by
    rw [abs_div,abs_of_pos hp,div_mul_cancel₀ _ (spatialWidth_pos ht).ne',
      div_mul_cancel₀ _ hp.ne']
  have he : exp (-(reachRate q/2)*(t : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) hp.le)
  rw [le_div_iff₀ hb]
  linarith only [h x hx,Calibration.cost_lower ht hz hu hd,he,beta_one_le t]

end
end KPZ.Fields
