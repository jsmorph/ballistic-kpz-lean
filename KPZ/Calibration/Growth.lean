module

public import KPZ.Calibration.PowerGrowth
public import KPZ.Calibration.Standard
public import KPZ.Calibration.FinitePressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

theorem pressure_lower_of_doubling {t B : ℝ≥0} (ht : 0 < t) (hB : 0 < B)
    (h : 2*beta t ≤ beta (B*t)) :
    1 / (B : ℝ) ≤ normalizedPressure (1/2) t := by
  have hβ : 1 < beta (B*t) := by linarith [beta_one_le t]
  have hp := NNReal.coe_pos.mpr ht
  have hB' := NNReal.coe_pos.mpr hB
  have he : beta (B*t) = 1 / tilt (B*t) := by
    rw [beta,max_eq_right]
    exact (lt_of_not_ge fun hle => hβ.not_ge (max_le le_rfl hle)).le
  have hq : 1 / beta (B*t) ≤ (1/2) / beta t :=
    (div_le_div_iff₀ (beta_pos _) (beta_pos _)).mpr (by linarith)
  have hq' := pressure_mono (one_div_pos.mpr (beta_pos _)).le
    (div_nonneg (by norm_num) (beta_pos _).le) hq
  rw [he,one_div_one_div,(tilt_spec (mul_pos hB ht)).2,NNReal.coe_mul] at hq'
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul_of_nonneg_left hq' hp.le)

variable {ν : ProbabilityMeasure ℝ} {m : ℝ≥0 → ℕ} {r : ℝ}

private theorem StandardLaw.pressure_zero (h : StandardLaw ν)
    (hν : GOERightTail (ν : Measure ℝ)) (hx : Crossing m)
    (hr : 0 < r) (hd : DistantCells m (1/2) r)
    {n : ℕ → ℝ≥0} (hn : Tendsto n atTop atTop)
    (hs : Tendsto (fun i => sigma (n i) / beta (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => normalizedPressure (1/2) (n i)) atTop (𝓝 0) := by
  have hz : 0 < (1/2 : ℝ) := by norm_num
  have hb : BoundedPressure (2*(1/2)) := by norm_num; exact bounded_pressure_one
  obtain ⟨C,_,he⟩ := finite_pressure_at hb hx hz hr hd
  apply tendsto_order.mpr
  constructor
  · intro x hx'
    exact Eventually.of_forall fun i => hx'.trans_le
      (mul_nonneg (n i).coe_nonneg (pressure_nonneg (div_nonneg hz.le (beta_pos _).le)))
  · intro x hx'
    obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop 2).and
      ((error_limit C).eventually (gt_mem_nhds hx'))).exists
    have hp : 0 < T := lt_of_lt_of_le (by norm_num) hT
    have hw := h.slab hν hn hs T hp
    rw [zero_mul,zero_mul] at hw
    have hl := log_mgf_limit_of_bounded hν hp (le_refl 0) hz.le hb hn hw
    simp only [mul_zero,zero_mul,exp_zero,integral_const,probReal_univ,one_smul,log_one] at hl
    have hlim := (hl.div_const (T : ℝ)).add_const (C * log (2*T) / T)
    rw [zero_div,zero_add] at hlim
    filter_upwards [hn.eventually he,hlim.eventually (gt_mem_nhds hT')] with i hi hi'
    apply lt_of_le_of_lt _ hi'
    rw [← add_div,le_div_iff₀ (NNReal.coe_pos.mpr hp)]
    linarith [hi T hT]

theorem StandardLaw.deviation_lower_at_doubling (h : StandardLaw ν)
    (hν : GOERightTail (ν : Measure ℝ)) (hx : Crossing m)
    (hr : 0 < r) (hd : DistantCells m (1/2) r) {B : ℝ≥0} (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, 2*beta t ≤ beta (B*t) → ε*beta t ≤ sigma t := by
  by_contra! h'
  have hseq (k : ℕ) :
      ∃ t : ℝ≥0, k ≤ t ∧ 2*beta t ≤ beta (B*t) ∧ sigma t / beta t < 1 / ((k : ℝ)+1) := by
    obtain ⟨t,ht,hu,hl⟩ := frequently_atTop.mp (h' (1 / ((k : ℝ)+1)) (by positivity)) k
    exact ⟨t,ht,hu,(div_lt_iff₀ (beta_pos _)).mpr hl⟩
  choose n h₁ h₂ h₃ using hseq
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono h₁ tendsto_natCast_atTop_atTop
  have hs := squeeze_zero
    (fun k => div_nonneg (sqrt_nonneg (heightVariance (n k))) (beta_pos (n k)).le)
    (fun k => (h₃ k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := h.pressure_zero hν hx hr hd hn hs
  apply (one_div_pos.mpr (NNReal.coe_pos.mpr hB)).not_ge
  apply ge_of_tendsto hp
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact pressure_lower_of_doubling hi hB (h₂ i)

theorem StandardLaw.beta_growth (h : StandardLaw ν)
    (hν : GOERightTail (ν : Measure ℝ)) (hx : Crossing m)
    (hr : 0 < r) (hd : DistantCells m (1/2) r) : BetaGrowth := by
  have hB : (1 : ℝ≥0) < 64 := by norm_num
  have hb := zero_lt_one.trans hB
  have hc : 2 < cubeScale 64 := by
    by_contra! hh
    have hu := pow_le_pow_left₀ (cubeScale_pos hb).le hh 3
    rw [cubeScale_cube] at hu
    norm_num at hu
  obtain ⟨ε,hε,h₁⟩ := h.deviation_lower_at_doubling hν hx hr hd hb
  obtain ⟨C,h₂⟩ := h.bounded_ratio_of_tail hν
  apply beta_growth_of_comparison (C := C) hB sigma hε
  filter_upwards [h₁,h₂,h.sigma_pos hν,(h.regular _ hb).eventually (lt_mem_nhds hc)] with t ht hu hs hl
  exact ⟨hs,(div_le_iff₀ (beta_pos _)).mp hu.2,((lt_div_iff₀ hs).mp hl).le,ht⟩

end Calibration

end
end KPZ
