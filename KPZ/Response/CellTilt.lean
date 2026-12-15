module

public import KPZ.Response.SingletonTilt
public import KPZ.Fields.Cell
public import KPZ.Calibration.KernelTail
public import KPZ.Calibration.KernelExtension

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

theorem reliable_crossing (h : LocalKernel 0.99) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop,
      1-δ ≤ (clocks t).real (connections (cellSize t) t (C * beta t)) := by
  obtain ⟨C,p,b,hC,_,hb,hk⟩ := h
  have hu' := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hu'
  obtain ⟨u,hu,h'⟩ := ((eventually_ge_atTop 1).and
    (hu'.eventually (gt_mem_nhds hδ))).exists
  have hu₀ := zero_lt_one.trans_le hu
  have ht := (tendsto_rpow_atTop hb).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine ⟨2+C*u^p,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hk,ht.eventually_ge_atTop u,Fields.angle_small]
    with t ht hK hs ha
  have he : (clocks t).real (connections (cellSize t) t ((2+C*u^p)*beta t))ᶜ ≤ δ := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((hK u hu hs).trans h'.le)
    intro ω hω hh
    have h₀ : (0:ℤ) ∈ cell (cellSize t) 0 := zero_mem_cell (cellSize_pos ht)
    apply hω
    rw [show (2+C*u^p)*beta t = 2*beta t + C * beta t * u^p by ring]
    exact Fields.cheap_of_accurate ht ha hh 0 h₀
  rw [probReal_compl_eq_one_sub (connections_measurable _ _ _)] at he
  linarith only [he]

theorem beta_short (hg : BetaGrowth) (M : ℝ) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ᶠ t : ℝ≥0 in atTop, M * beta (t/K) ≤ beta t := by
  obtain ⟨c,η,hc,hη,h⟩ := hg
  have hb := ((tendsto_rpow_atTop hη).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)).const_mul_atTop hc
  obtain ⟨K,hK,hM⟩ := ((eventually_ge_atTop (1:ℝ≥0)).and (hb.eventually_ge_atTop M)).exists
  have hk := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop K] with t ht
  have h₁ := h (t/K) t ((one_le_div hk).mpr ht) (div_le_self t.coe_nonneg hK)
  rw [NNReal.coe_div,div_div_cancel₀ (NNReal.coe_pos.mpr (hk.trans_le ht)).ne'] at h₁
  exact (le_div_iff₀ (beta_pos _)).mp (hM.trans h₁)

private theorem retain_deficit {d v A P Y : ℝ} (hd : 0 < d)
    (hY : 0 < Y) (hu : Y ≤ 1-d/2) (hP : P ≤ 1) (hp : 1-d/8 ≤ P)
    (hv : v ≤ log (1+d/8)) (h : P*A ≤ exp v*Y) : A ≤ exp (-(d/4)) := by
  have h₁ : 0 < P := by linarith only [hY,hu,hp]
  have he := (le_log_iff_exp_le (by positivity)).mp hv
  have h₂ := h.trans ((mul_le_mul_of_nonneg_right he hY.le).trans
    (mul_le_mul_of_nonneg_left hu (by positivity)))
  refine le_trans ?_ (add_one_le_exp (-(d/4)))
  apply le_of_mul_le_mul_left _ h₁
  linarith only [h₂,hp,mul_le_mul_of_nonneg_left hP hd.le,sq_nonneg d]

/-- A short independent initial connection changes a free choice of start
in a cell into a singleton start.  The resulting tilt retains a fixed
deficit when the cell is a small fraction of the panel width. -/
theorem cell_deficit (hg : BetaGrowth) (hu : BetaUpperGrowth) (hk : LocalKernel 0.99) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∃ q c : ℝ, 0 < q ∧ 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop,
      cellMGF (cellSize (t/K)) (q / beta t) t ≤ exp (-c) := by
  obtain ⟨q,d,hq,hd,hd'⟩ := singleton_deficit hg hu (hk.estimates_of_fixed.finite_pressure hg)
  obtain ⟨C,hC,h⟩ := reliable_crossing hk (show 0 < d/8 by positivity)
  have hl : 0 < log (1+d/8) := log_pos (by linarith only [hd])
  obtain ⟨K,hK,hK'⟩ := beta_short hg (q/2 * C / log (1+d/8))
  have hk' := zero_lt_one.trans_le hK
  have hs : Tendsto (fun t : ℝ≥0 => t/K) atTop atTop := tendsto_id.atTop_div_const hk'
  have ht : Tendsto (fun t : ℝ≥0 => t/K + t) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_id
  refine ⟨K,hK,q/2,d/4,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hs.eventually h,hK',ht.eventually hd']
    with t ht₀ hp h₁ h₂
  have hb := beta_pos t
  have hq' := (div_pos (half_pos hq) hb).le
  have ha := prepend_cell (cellSize_pos (div_pos ht₀ hk')) hq' (t/K) t (C*beta (t/K))
  have hh := short_extension ht₀ (div_le_self ht₀.le hK) hq hd.le h₂
  refine retain_deficit hd (centeredMGF_pos hq' _) hh measureReal_le_one hp ?_ ha
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  rw [div_mul_eq_mul_div,div_le_iff₀ hl] at h₁
  linarith only [h₁]

end Response

end
end KPZ
