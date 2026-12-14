module

public import KPZ.Deficit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

theorem normalized_gap {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    (∫ ω, gap (⌊t/s⌋₊ * mean s) ω ∂clocks t) / (t : ℝ) ≤
      √((second s / s) / t) := by
  let n := ⌊t/s⌋₊
  let b := (n : ℝ) * mean s
  have h := deficit_blocks s (t - n*s) n
  rw [tsub_add_cancel_of_le (block_time hs t)] at h
  have hs' := NNReal.coe_pos.mpr hs
  have ht' := NNReal.coe_pos.mpr ht
  have hn : (n : ℝ) ≤ (t : ℝ) / s := by
    rw [← NNReal.coe_div,← NNReal.coe_natCast,NNReal.coe_le_coe]
    exact Nat.floor_le (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right
    (((integral_sq_le (gap_integrable t b) (gap_sq_integrable t b)).trans h).trans
      (mul_le_mul_of_nonneg_right hn (second_nonneg s))) (sq_nonneg (t : ℝ)))
  exact le_of_eq (by field_simp)

theorem absolute_error {t : ℝ≥0} (ht : 0 < t) (b : ℝ) (hb : b ≤ speed * t) :
    (∫ ω, |(seed 0 ω : ℝ) / t - speed| ∂clocks t) ≤
      2 * (speed - b / t + (∫ ω, gap b ω ∂clocks t) / t) := by
  let u := speed * (t : ℝ)
  have hi := seed_integrable t 0
  have hg := gap_integrable t b
  have ht' := NNReal.coe_pos.mpr ht
  have he : (∫ ω, |(seed 0 ω : ℝ) - u| ∂clocks t) ≤
      mean t + (u - 2*b) + 2 * ∫ ω, gap b ω ∂clocks t := by
    have h1 : Integrable (fun ω => (seed 0 ω : ℝ) + (u - 2*b)) (clocks t) :=
      hi.add (integrable_const _)
    calc
      _ ≤ ∫ ω, (seed 0 ω : ℝ) + (u - 2*b) + 2 * gap b ω ∂clocks t := by
        apply integral_mono (hi.sub (integrable_const u)).abs (h1.add (hg.const_mul 2))
        intro ω
        have hl : b - seed 0 ω ≤ gap b ω := le_max_right _ _
        have hn : 0 ≤ gap b ω := le_max_left _ _
        change |(seed 0 ω : ℝ) - u| ≤ (seed 0 ω : ℝ) + (u - 2*b) + 2 * gap b ω
        apply abs_le.mpr
        change b ≤ u at hb
        constructor <;> linarith
      _ = _ := by
        rw [integral_add h1 (hg.const_mul 2),integral_add hi (integrable_const _),
          integral_const,probReal_univ,one_smul,integral_const_mul]
        rfl
  have eq (a : ℝ) : |a / t - speed| = |a - u| / t := by
    rw [show a / t - speed = (a-u) / t by unfold u; field_simp,abs_div,abs_of_pos ht']
  simp_rw [eq, integral_div]
  apply (div_le_iff₀ ht').mpr
  apply he.trans
  have h := mean_le_speed t
  unfold u
  field_simp
  linarith

theorem seed_speed_L1 :
    Tendsto (fun t : ℝ≥0 => ∫ ω, |(seed 0 ω : ℝ) / t - speed| ∂clocks t) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
    ha.trans_le (integral_nonneg (fun _ => abs_nonneg _)), ?_⟩
  intro ε hε
  obtain ⟨s,hs,hr⟩ := ratio_approx mean_nonneg (show speed - ε/2 < speed by linarith)
  have hroot := ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop
    (second s / s)).sqrt
  rw [sqrt_zero] at hroot
  have hl := (((block_ratio (mean s) hs).const_sub speed).add hroot).const_mul 2
  have hsmall : 2 * (speed - mean s / (s : ℝ) + 0) < ε := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0), hl.eventually (gt_mem_nhds hsmall)] with t ht h
  have hb := ((super_blocks mean_nonneg mean_superadditive s _).trans (mean_mono (block_time hs t))).trans (mean_le_speed t)
  exact lt_of_le_of_lt ((absolute_error ht _ hb).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (normalized_gap hs ht) _) (by norm_num))) h

theorem height_speed_L1 :
    Tendsto (fun t : ℝ≥0 => ∫ ω, |(height 0 ω : ℝ) / t - speed| ∂clocks t) atTop (𝓝 0) := by
  refine seed_speed_L1.congr fun t => ?_
  rw [height_reversal]
  exact (integral_preserving (reverse_clocks t)
    (f := fun ω => |(seed 0 ω : ℝ) / t - speed|) (by fun_prop)).symm

theorem height_speed_probability {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 =>
      (clocks t).real {ω | ε ≤ |(height 0 ω : ℝ) / t - speed|}) atTop (𝓝 0) := by
  have hh := height_speed_L1.div_const ε
  rw [zero_div] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun t => ?_) hh
  have hi : Integrable (fun ω => (height 0 ω : ℝ)) (clocks t) := by
    simpa using height_pow_integrable t 0 1
  apply (le_div_iff₀ hε).mpr
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (f := fun ω => |(height 0 ω : ℝ) / t - speed|)
    (Eventually.of_forall fun _ => abs_nonneg _)
    (((hi.div_const _).sub (integrable_const _)).abs) ε

end
end KPZ
