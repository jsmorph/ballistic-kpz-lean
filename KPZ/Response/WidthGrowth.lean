module

public import KPZ.Response.RelativeWidth
public import KPZ.Response.BetaUpperGrowth
public import KPZ.Response.ScaleGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Fields Calibration

variable {s t T : ℝ≥0} {γ K L : ℝ}

private theorem compare_squares (hs : 0 < s) (ht : s ≤ t) (hK : 0 < K) (hL : 0 < L)
    (hb : beta t^2 ≤ K*spatialWidth t) (hw : spatialWidth s ≤ L*beta s^2)
    (hg : ((t:ℝ)/s)^γ*spatialWidth t ≤ 4*((t:ℝ)/s)*spatialWidth s) :
    beta t ≤ √(4*K*L) * ((t:ℝ)/s)^(1/2-γ/2) * beta s := by
  have hx : 0 < (t:ℝ)/s := div_pos (NNReal.coe_pos.mpr (hs.trans_le ht)) hs
  have h := mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 4*((t:ℝ)/s)))) hK.le
  have h₀ := beta_pos s
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),← rpow_mul_natCast hx.le,
    show (1/2-γ/2)*(↑(2:ℕ):ℝ) = 1-γ by push_cast;ring,rpow_sub hx,rpow_one]
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos hx _)]
  linarith only [h,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ((t:ℝ)/s)^γ)]

private theorem floor_scales (hs : 1 ≤ s) (ht : s ≤ t) (hT : 1 ≤ T) :
    ((↑(max t T):ℝ)/↑(max s T)) ≤ (t:ℝ)/s ∧
      beta (max s T) ≤ beta T/beta 1 * beta s := by
  have hs₀ := zero_lt_one.trans_le hs
  have hT₀ := zero_lt_one.trans_le hT
  constructor
  · rw [NNReal.coe_max,NNReal.coe_max]
    rcases le_total (T:ℝ) t with he|he
    · rw [max_eq_left he]
      exact div_le_div_of_nonneg_left t.coe_nonneg hs₀ (le_max_left _ _)
    · rw [max_eq_right he,max_eq_right ((NNReal.coe_le_coe.mpr ht).trans he),
        div_self (NNReal.coe_pos.mpr hT₀).ne']
      exact (one_le_div (NNReal.coe_pos.mpr hs₀)).mpr ht
  · rcases le_total T s with he|he
    · rw [max_eq_left he]
      exact le_mul_of_one_le_left (beta_pos _).le
        ((one_le_div (beta_pos _)).mpr (beta_mono one_pos hT))
    · rw [max_eq_right he,div_mul_eq_mul_div,le_div_iff₀ (beta_pos _)]
      exact mul_le_mul_of_nonneg_left (beta_mono one_pos hs) (beta_pos _).le

theorem beta_upper_of_width (ha : AngularContraction)
    (hK : 0 < K) (hL : 0 < L) (h : ∀ᶠ t : ℝ≥0 in atTop,
      beta t^2 ≤ K * spatialWidth t ∧ spatialWidth t ≤ L * beta t^2) : BetaUpperGrowth := by
  obtain ⟨γ,hγ,hγ',hg⟩ := Diameter.scale_gain ha
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (h.and hg))
  let C := √(4*K*L)
  let R := beta T/beta 1
  have hC : 0 < C := by unfold C; positivity
  have hR : 0 < R := div_pos (beta_pos T) (beta_pos 1)
  refine ⟨C*R,γ/2,mul_pos hC hR,half_pos hγ,?_⟩
  intro s t hs ht
  have hs' := le_max_right s T
  have hm : max s T ≤ max t T := max_le_max ht le_rfl
  obtain ⟨hu,hb⟩ := floor_scales hs ht (hT _ le_rfl).1
  obtain ⟨h₁,h₂,h₃⟩ := hT _ hs'
  have hl := compare_squares (zero_lt_one.trans_le h₁) hm hK hL
    (hT _ (le_max_right t T)).2.1.1 h₂.2 (h₃ _ hm).1
  have hx := rpow_le_rpow (by positivity) hu (by linarith only [hγ'] : 0 ≤ 1/2-γ/2)
  rw [div_le_iff₀ (beta_pos _)]
  apply (beta_mono (zero_lt_one.trans_le (hs.trans ht)) (le_max_left _ _)).trans
  apply hl.trans
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hx hC.le) hb (beta_pos _).le (by positivity)
  exact hh.trans_eq (by unfold R; ring)

theorem JointLimits.beta_upper {V D : ℝ≥0} (h : JointLimits V D)
    (hV : 0 < V) (hD : 0 < D) (ha : AngularContraction) (hg : BetaGrowth) :
    BetaUpperGrowth := by
  obtain ⟨_,_,hK,hL,hw⟩ := h.width_comparison hV hD hg
  exact beta_upper_of_width ha hK hL hw

end Response

end
end KPZ
