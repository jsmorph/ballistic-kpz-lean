module

public import KPZ.Response.Asymptotic
public import KPZ.Scale

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {V D : ℝ≥0}

theorem JointLimits.width_ratio (h : JointLimits V D) (hV : 0 < V)
    (hb : Tendsto beta atTop atTop) :
    Tendsto (fun n : ℕ => spatialWidth n / beta n ^ 2) atTop (𝓝 ((D:ℝ) / V)) := by
  have hv := NNReal.coe_pos.mpr hV
  have ht : Tendsto (fun n : ℕ => (fixedRadius 1 n : ℝ) / beta n ^ 2)
      atTop (𝓝 ((D:ℝ) / V)) := by
    apply (h.width_limit.div_const (V:ℝ)).congr'
    exact Eventually.of_forall fun n => by field_simp
  have hs := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hb.comp tendsto_natCast_atTop_atTop)).const_div_atTop 1
  have hl := ht.sub hs
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [fixedRadius,Nat.cast_one,one_pow,one_mul]
    exact (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (width_pos_nat hn).le)).le
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (by simpa using fixedRadius_lower 1 n) (by positivity)

theorem JointLimits.spatial_coefficient (h : JointLimits V D) (hV : 0 < V)
    (hb : Tendsto beta atTop atTop) {P : ℝ} (hP : 0 < P)
    (hp : Tendsto (fun t : ℝ≥0 => beta t^3 / (t:ℝ)) atTop (𝓝 P)) :
    Tendsto (fun t : ℝ≥0 => spatialWidth t / (t:ℝ)^(2/3:ℝ))
      atTop (𝓝 ((D:ℝ) / V * P^(2/3:ℝ))) := by
  have hn : Tendsto (fun n : ℕ => spatialWidth n ^ (3/2:ℝ) / (n:ℝ))
      atTop (𝓝 (((D:ℝ)/V)^(3/2:ℝ) * P)) := by
    have hw := (h.width_ratio hV hb).rpow_const (p := 3/2) (Or.inr (by norm_num))
    apply (hw.mul (hp.comp tendsto_natCast_atTop_atTop)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ha := zero_lt_one.trans_le (beta_one_le (n : ℝ≥0))
    rw [div_rpow (width_pos_nat hn).le (sq_nonneg _),← rpow_natCast_mul ha.le,
      show (↑(2:ℕ):ℝ)*(3/2:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
    simp only [Function.comp_apply,NNReal.coe_natCast]
    field_simp
  have hm : MonotoneOn (fun t => spatialWidth t ^ (3/2:ℝ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    have ht := zero_lt_one.trans_le (show 1 ≤ x from hx)
    exact rpow_le_rpow (spatialWidth_pos ht).le (spatialWidth_mono ht hxy) (by norm_num)
  have ht := (continuous_time_ratio _ hm hn).rpow_const (p := 2/3) (Or.inr (by norm_num))
  have he (x : ℝ) (hx : 0 ≤ x) : (x^(3/2:ℝ))^(2/3:ℝ) = x := by
    rw [← rpow_mul hx,show (3/2:ℝ)*(2/3) = 1 by norm_num,rpow_one]
  rw [mul_rpow (by positivity) hP.le,he _ (by positivity)] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [div_rpow (rpow_nonneg (spatialWidth_pos ht).le _) t.coe_nonneg,he _ (spatialWidth_pos ht).le]

end Response

end
end KPZ
