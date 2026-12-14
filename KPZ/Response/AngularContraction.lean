module

public import KPZ.Response.ProfileMoments
public import KPZ.Fields.Near

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration Fields

variable {V D : ℝ≥0}

theorem JointLimits.spatial_ratio_nat (h : JointLimits V D) (hV : 0 < V) (hD : 0 < D)
    (hg : BetaGrowth) {k : ℕ} (hk : 0 < k)
    (hr : Tendsto (fun t : ℝ≥0 => beta (k*t) / beta t) atTop (𝓝 (cubeScale k))) :
    Tendsto (fun n : ℕ => spatialWidth (k*n : ℕ) / spatialWidth n)
      atTop (𝓝 (cubeScale k ^ 2)) := by
  have h₁ := h.width_ratio hV hg.tendsto
  have h₂ := h₁.comp (show Tendsto (fun n : ℕ => k*n) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hk) tendsto_id)
  have hs := (hr.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).pow 2
  have hv := NNReal.coe_pos.mpr hV
  have hd := NNReal.coe_pos.mpr hD
  have hp := div_pos hd hv
  have hu := (h₂.div h₁ hp.ne').mul hs
  rw [div_self hp.ne',one_mul] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,Function.comp_apply,Nat.cast_mul]
  have hw := width_pos_nat hn
  have ha := beta_pos (n:ℝ≥0)
  have hb := beta_pos ((k:ℝ≥0)*n)
  field_simp

private theorem contraction_of_naturals {k : ℕ} (hk : 0 < k)
    (h : ∀ᶠ n : ℕ in atTop, 4 * angularWidth (k*n:ℕ) ≤ angularWidth n) :
    AngularContraction := by
  have hk' : 0 < (k:ℝ≥0) := by positivity
  let m (t : ℝ≥0) := ⌊(t:ℝ) / k⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
    ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (by positivity))
  refine ⟨2*k,by exact_mod_cast (show 1 ≤ 2*k by omega),?_⟩
  filter_upwards [hm.eventually h,hm.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with t ht ht' hp
  have hl : ((k*m t:ℕ):ℝ≥0) ≤ t := by
    rw [← NNReal.coe_le_coe,NNReal.coe_natCast,Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hu : t/(2*k) ≤ (m t:ℝ≥0) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,
      NNReal.coe_natCast,mul_comm (2:ℝ),← div_div]
    have h1 : (1:ℝ) ≤ m t := by exact_mod_cast ht'
    have h2 : (t:ℝ)/k < (m t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hm' : 0 < ((k*m t:ℕ):ℝ≥0) := by positivity
  exact (mul_le_mul_of_nonneg_left (angularWidth_antitone hm' hl) (by norm_num)).trans
    (ht.trans (angularWidth_antitone (by positivity) hu))

theorem JointLimits.angular_contraction (h : JointLimits V D) (hV : 0 < V) (hD : 0 < D)
    (hg : BetaGrowth) (hr : ∀ u : ℝ≥0, 0 < u →
      Tendsto (fun t => beta (u*t) / beta t) atTop (𝓝 (cubeScale u))) :
    AngularContraction := by
  have hk : 0 < (512:ℕ) := by norm_num
  have hp := h.spatial_ratio_nat hV hD hg hk (hr _ (by positivity))
  have he : cubeScale (512:ℕ) = 8 := by
    rw [← pow_left_inj₀ (cubeScale_pos (by positivity)).le (by norm_num : (0:ℝ) ≤ 8)
      (by decide : 3 ≠ 0),cubeScale_cube]
    norm_num
  rw [he] at hp
  apply contraction_of_naturals hk
  filter_upwards [hp.eventually (gt_mem_nhds (by norm_num : (8:ℝ)^2 < 128)),
    eventually_gt_atTop 0] with n hn hn'
  rw [div_lt_iff₀ (width_pos_nat hn')] at hn
  rw [spatialWidth,spatialWidth,NNReal.coe_natCast,NNReal.coe_natCast,Nat.cast_mul (α := ℝ),
    Nat.cast_ofNat] at hn
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith

end Response

end
end KPZ
