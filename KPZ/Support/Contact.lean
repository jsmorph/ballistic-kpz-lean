module

public import KPZ.Support.Dual
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace KPZ

open Filter Set Topology Asymptotics
noncomputable section

def slopePlus (b : ℝ) := derivWithin profile (Ioi b) b
def slopeMinus (b : ℝ) := derivWithin profile (Iio b) b

variable {b m : ℝ}

theorem profile_right (hb : |b| < 1) : HasDerivWithinAt profile (slopePlus b) (Ioi b) b := by
  have h : b ∈ interior (Icc (-1 : ℝ) 1) := by rw [interior_Icc]; exact abs_lt.mp hb
  simpa [slopePlus,derivWithin.neg] using
    (profile_concave.neg.hasDerivWithinAt_rightDeriv_of_mem_interior h).neg

theorem profile_left (hb : |b| < 1) : HasDerivWithinAt profile (slopeMinus b) (Iio b) b := by
  have h : b ∈ interior (Icc (-1 : ℝ) 1) := by rw [interior_Icc]; exact abs_lt.mp hb
  simpa [slopeMinus,derivWithin.neg] using
    (profile_concave.neg.hasDerivWithinAt_leftDeriv_of_mem_interior h).neg

theorem slope_order (hb : |b| < 1) : slopePlus b ≤ slopeMinus b := by
  have h : b ∈ interior (Icc (-1 : ℝ) 1) := by rw [interior_Icc]; exact abs_lt.mp hb
  simpa [slopePlus,slopeMinus,derivWithin.neg] using
    profile_concave.neg.leftDeriv_le_rightDeriv_of_mem_interior h

theorem support_line (hb : |b| < 1) (hm : m ∈ Icc (slopePlus b) (slopeMinus b))
    {a : ℝ} (ha : |a| ≤ 1) : profile a ≤ profile b + m*(a-b) := by
  rcases lt_trichotomy b a with h|h|h
  · have hl := (profile_concave.slope_le_of_hasDerivWithinAt_Ioi
      (abs_le.mp hb.le) (abs_le.mp ha) h (profile_right hb)).trans hm.1
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hl
    linarith
  · simp [h]
  · have hl := hm.2.trans (profile_concave.le_slope_of_hasDerivWithinAt_Iio
      (abs_le.mp ha) (abs_le.mp hb.le) h (profile_left hb))
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hl
    linarith

theorem support_dual (hb : |b| < 1) (hm : m ∈ Icc (slopePlus b) (slopeMinus b)) :
    dual (-m) = profile b - m*b := by
  obtain ⟨a,ha,he⟩ := dual_max (-m)
  linarith [support_line hb hm ha,le_dual (-m) hb.le]

theorem support_rate (hb : |b| < 1) (hm : m ∈ Icc (slopePlus b) (slopeMinus b)) :
    speed ≤ profile b - m*b := by
  rw [← support_dual hb hm]
  exact speed_le_dual _

theorem contact_right (hb : |b| < 1) :
    (fun h => profile (b+h) - profile b - slopePlus b*h) =o[𝓝[>] (0 : ℝ)] fun h => h := by
  have ht : Tendsto (fun h => b+h) (𝓝[>] (0 : ℝ)) (𝓝[>] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).const_add b
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact lt_add_of_pos_right b hh
  simpa [Function.comp_def,smul_eq_mul,mul_comm] using
    (profile_right hb).isLittleO.comp_tendsto ht

theorem contact_left (hb : |b| < 1) :
    (fun h => profile (b+h) - profile b - slopeMinus b*h) =o[𝓝[<] (0 : ℝ)] fun h => h := by
  have ht : Tendsto (fun h => b+h) (𝓝[<] (0 : ℝ)) (𝓝[<] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).const_add b
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact add_lt_of_neg_right b hh
  simpa [Function.comp_def,smul_eq_mul,mul_comm] using
    (profile_left hb).isLittleO.comp_tendsto ht

end
end KPZ
