module

public import KPZ.UniformScores

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

theorem shape_error_power {a C : ℝ} (ha : 1/2 < a) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, shapeError t ≤ C * t^a := by
  let r := 2*a-1
  have hr : 0 < r := by unfold r; linarith
  have h := (isLittleO_log_rpow_atTop hr).def
    (show 0 < C^2 / (2 : ℝ)^r by positivity)
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually h,
    eventually_gt_atTop 0] with t he ht
  simp only [id_eq,norm_eq_abs] at he
  rw [abs_of_pos (rpow_pos_of_pos (by positivity) _),mul_rpow (by norm_num) ht.le,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)] at he
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) ht.le)
  rw [mul_pow,← rpow_two (t^a),← rpow_mul ht.le,mul_left_comm]
  refine le_of_eq (congrArg (fun y => C^2 * y) ?_)
  rw [show a*2 = 1+r by unfold r; ring,rpow_add ht,rpow_one]

private theorem factor_bound {q u : ℝ} (hq : q < 1) (hu : 1 ≤ u) :
    timeFactor (u+1) ≤ (scoreFactor q 2 + 38) * u ∧
    scoreFactor q (u+1) + 2 ≤ (scoreFactor q 2 + 38) * u := by
  have hq' := sub_pos.mpr hq
  have h : timeFactor (u+1) ≤ timeFactor 2 * u := by unfold timeFactor; linarith
  constructor
  · have := mul_nonneg (scoreFactor_pos hq (show (0 : ℝ) < 2 by norm_num)).le
      (zero_le_one.trans hu)
    unfold timeFactor at h ⊢
    linarith
  · have hh : scoreFactor q (u+1) ≤ scoreFactor q 2 * u := by
      rw [scoreFactor,scoreFactor,div_mul_eq_mul_div,mul_assoc]
      apply div_le_div_of_nonneg_right _ hq'.le
      exact mul_le_mul_of_nonneg_left (by linarith) speed_pos.le
    linarith

theorem interior_margins {q θ δ ε : ℝ} (hq : q < 1) (hε : 0 < ε)
    (hθ : δ+1/2 < θ) (hθ' : θ ≤ 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t : ℝ)^δ →
      timeFactor (u+1) * shapeError t ≤ t ∧
      scoreFactor q (u+1) * shapeError t ≤ (1-q)*t ∧
      (scoreFactor q (u+1)+2) * shapeError t ≤ ε * (t : ℝ)^θ := by
  let C := scoreFactor q 2 + 38
  let c := min (min 1 (1-q)) ε
  have hC : 0 < C := by unfold C; linarith [scoreFactor_pos hq (show (0 : ℝ) < 2 by norm_num)]
  have hc : 0 < c := lt_min (lt_min zero_lt_one (sub_pos.mpr hq)) hε
  have hs := shape_error_power (show 1/2 < θ-δ by linarith) (div_pos hc hC)
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually hs,
    eventually_ge_atTop 1] with t h ht u hu hu'
  have hp : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hp' := zero_lt_one.trans_le hp
  have he : ∀ a : ℝ, a ≤ C*u → a * shapeError t ≤ c * (t : ℝ)^θ := by
    intro a ha
    calc
      _ ≤ C * (t : ℝ)^δ * (c / C * (t : ℝ)^(θ-δ)) :=
        mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left hu' hC.le))
          h (sqrt_nonneg _) (by positivity)
      _ = c * (t : ℝ)^θ := by
        rw [mul_mul_mul_comm,mul_div_cancel₀ _ hC.ne',← rpow_add hp',add_sub_cancel]
  obtain ⟨h₁,h₂⟩ := factor_bound hq hu
  have hd := rpow_le_rpow_of_exponent_le hp hθ'
  rw [rpow_one] at hd
  refine ⟨(he _ h₁).trans ?_,(he _ (le_trans (by linarith) h₂)).trans ?_,
    (he _ h₂).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))⟩
  · exact (mul_le_mul (le_trans (min_le_left _ _) (min_le_left _ _))
      hd (by positivity) zero_le_one).trans_eq (one_mul _)
  · exact mul_le_mul (le_trans (min_le_left _ _) (min_le_right _ _))
      hd (by positivity) (sub_nonneg.mpr hq.le)

end
end KPZ.Fields
