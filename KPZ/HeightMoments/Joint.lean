module

public import KPZ.HeightMoments.Approximation
public import KPZ.HeightMoments.Minimum
public import KPZ.Fields.MeanBounds
public import KPZ.Calibration.Moments

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Intervals Real

variable {c : ℝ} {X : Slice → ℝ} {t : ℝ≥0}

/-- Joint weight of the centered score and the maximal portion cost. -/
def weight (c : ℝ) (t : ℝ≥0) (X : Slice → ℝ) (ξ : Timeline) :=
  exp (c/beta t * (|X (ξ (0,t))-speed*t|+Z t ξ))

theorem ScoreRange.weight (h : ScoreRange X) (c : ℝ) (t : ℝ≥0) :
    Measurable (HeightMoments.weight c t X) := by
  have := h.measurable
  unfold HeightMoments.weight
  fun_prop

private theorem split {a b r z : ℝ} (hz : 0 < z) (h₁ : z ≤ 1) (hr : 0 ≤ r)
    (ha : -a ≤ r) (hb : a ≤ b) (t : ℝ≥0) :
    exp ((z/2)/beta t * (|a|+r)) ≤ exp (1/beta t*b)+exp (z/beta t*r) := by
  have hb' := beta_pos t
  rcases le_total b r with h|h
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [exp_le_exp,div_mul_eq_mul_div,div_mul_eq_mul_div _ (beta t) _]
    apply div_le_div_of_nonneg_right _ hb'.le
    have he := abs_le.mpr (show -r ≤ a ∧ a ≤ r from ⟨neg_le.mp ha,hb.trans h⟩)
    linarith only [mul_le_mul_of_nonneg_left he hz.le]
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  rw [exp_le_exp,div_mul_eq_mul_div,div_mul_eq_mul_div _ (beta t) _]
  apply div_le_div_of_nonneg_right _ hb'.le
  have he := abs_le.mpr (show -b ≤ a ∧ a ≤ b from ⟨neg_le.mp (ha.trans h),hb⟩)
  linarith only [mul_le_mul_of_nonneg_left he hz.le,mul_le_mul_of_nonneg_left h hz.le,
    mul_le_mul_of_nonneg_right h₁ (hr.trans h)]

theorem joint_exponential :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
      Integrable (weight c t X) process ∧ (∫ ξ, weight c t X ξ ∂process) ≤ C := by
  obtain ⟨z,hz,hz',h⟩ := vertical_exponential
  refine ⟨z/2,exp 1+exp speed*2,by positivity,by positivity,fun t ht X hX => ?_⟩
  let F (ω : Slice) := exp (1/beta t*(free ω-speed*t))
  let G (ξ : Timeline) := exp (z/beta t*Z t ξ)
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hi : Integrable (fun ξ : Timeline => F (ξ (0,t))) process :=
    (initial_law t).integrable_comp_of_integrable (seed_centered_integrable
      (one_div_pos.mpr (beta_pos t)).le _)
  have hj : Integrable G process := Z_integrable t (fun r => exp (z/beta t*r)) (by fun_prop)
  have hs : ∀ᵐ ξ ∂process, weight (z/2) t X ξ ≤ F (ξ (0,t))+G ξ := by
    filter_upwards [ordered t,(initial_law t).quasiMeasurePreserving.ae (hX.range t)] with ξ he hr
    exact split hz (by linarith) (Z_nonneg _ _)
      (by rw [neg_sub]; exact (sub_le_sub_left hr.1 _).trans he.lower)
      (sub_le_sub hr.2 le_rfl) t
  have hw : Integrable (weight (z/2) t X) process := by
    apply (hi.add hj).mono' (hX.weight _ _).aestronglyMeasurable
    filter_upwards [hs] with ξ hξ
    rwa [Real.norm_of_nonneg (show 0 ≤ weight (z/2) t X ξ from (exp_pos _).le)]
  refine ⟨hw,(integral_mono_ae hw (hi.add hj) hs).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_preserving (initial_law t)
    (show Measurable F by unfold F free; fun_prop)]
  exact add_le_add (seed_cost_mgf ht') (h t ht)


theorem marginal_exponential :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X, ScoreRange X →
      Integrable (fun ω => exp (c/beta t * |X ω-speed*t|)) (clocks t) ∧
      (∫ ω, exp (c/beta t * |X ω-speed*t|) ∂clocks t) ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := joint_exponential
  refine ⟨c,C,hc,hC,fun t ht X hX => ?_⟩
  obtain ⟨hi,hj⟩ := h t ht X hX
  let F (ω : Slice) := exp (c/beta t*|X ω-speed*t|)
  have hf : Measurable F := by have := hX.measurable; unfold F; fun_prop
  have hw (ξ : Timeline) : F (ξ (0,t)) ≤ weight c t X ξ :=
    exp_monotone (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Z_nonneg _ _))
      (div_pos hc (beta_pos t)).le)
  have hk : Integrable (fun ξ : Timeline => F (ξ (0,t))) process := by
    apply hi.mono' (hf.comp (initial_law t).measurable).aestronglyMeasurable
    refine ae_of_all _ fun ξ => ?_
    rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ F (ξ (0,t)) from (exp_pos _).le)]
    exact hw ξ
  refine ⟨((initial_law t).integrable_comp hf.aestronglyMeasurable).mp hk,?_⟩
  rw [← integral_preserving (initial_law t) hf]
  exact (integral_mono hk hi hw).trans hj

theorem calibration_tail : Calibration.CenteredTail := by
  obtain ⟨c,C,hc,_,h⟩ := marginal_exponential
  refine ⟨c,C,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht using (h t ht free free_range).2

end
end KPZ.HeightMoments
