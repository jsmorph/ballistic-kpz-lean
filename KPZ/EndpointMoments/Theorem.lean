module

public import KPZ.EndpointMoments.Grid
public import KPZ.EndpointMoments.Paths

@[expose] public section

namespace KPZ.EndpointMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Calibration Fields Real
noncomputable section

variable {α a : ℝ} {t : ℝ≥0} {x : ℤ} {n : ℕ}

open Barrier HeightMoments Intervals

def weight (z α : ℝ) (n : ℕ) (x : ℤ) (ξ : Timeline) :=
  exp (z / envelope α n * (Z0 n x ξ + |Q0 n 0 x (ξ (0,n))|))

@[fun_prop] theorem measurable_weight (z α : ℝ) (n : ℕ) (x : ℤ) :
    Measurable (weight z α n x) := by
  unfold weight
  fun_prop

private theorem weight_le {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (α : ℝ) (hn : 1 ≤ n)
    (x : ℤ) {ξ : Timeline} (h : Ordered n ξ) :
    weight (z/2) α n x ξ ≤ exp (1/beta n*((seed 0 (ξ (0,n)):ℝ)-speed*n)) +
      exp (2*speed) * exp (z / envelope α n * cost {0} {x} (units n ξ)) := by
  have hb := beta_pos n
  have ha := beta_le_envelope α (show 1 ≤ (n:ℝ≥0) by exact_mod_cast hn)
  have hp := hb.trans_le ha
  have hr := div_pos hz hp
  have hr' := (div_le_self hz.le ((beta_one_le _).trans ha)).trans hz'
  have hw := (div_le_div_of_nonneg_left hz.le hb ha).trans (div_le_div_of_nonneg_right hz' hb.le)
  have hl := Q0_le_Z0 h x
  have hs := score0_le_seed h.finite x
  rw [NNReal.coe_natCast] at hs
  let b := (seed 0 (ξ (0,n)):ℝ) - speed*n
  have hu : -Q0 n 0 x (ξ (0,n)) ≤ b := by
    rw [Q0,NNReal.coe_natCast,neg_sub]
    exact sub_le_sub_right hs _
  unfold weight
  rw [div_right_comm z 2]
  rcases le_total b (Z0 n x ξ) with he|he
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [← exp_add,exp_le_exp]
    have hv := abs_le.mpr ⟨neg_le.mp (hu.trans he),hl⟩
    linarith only [mul_le_mul_of_nonneg_left hv hr.le,
      mul_le_mul_of_nonneg_left (Z0_le_integer h x) hr.le,
      mul_le_mul_of_nonneg_right hr' speed_pos.le]
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [exp_le_exp]
  have hv := abs_le.mpr ⟨neg_le.mp hu,hl.trans he⟩
  change _ ≤ 1/beta n*b
  linarith only [mul_le_mul_of_nonneg_left hv hr.le,mul_le_mul_of_nonneg_left he hr.le,
    mul_le_mul_of_nonneg_right hw ((Z0_nonneg n x ξ).trans he)]

private theorem estimate {z M : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (hn : 1 ≤ n)
    (h : (∫ ω, exp (z / envelope α n * cost {0} {x} ω) ∂grid 1 n) ≤ M) :
    Integrable (weight (z/2) α n x) process ∧
    (∫ ξ, weight (z/2) α n x ξ ∂process) ≤ exp 1 + exp (2*speed)*M := by
  let f (ω : Slice) := exp (1/beta n * ((seed 0 ω:ℝ) - speed*(↑n:ℝ≥0)))
  let g (ω : Sample n) := exp (z / envelope α n * cost {0} {x} ω)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := (measurable_const.mul (cost_measurable _ _)).exp
  have hi : Integrable (f ∘ fun ξ : Timeline => ξ (0,(↑n:ℝ≥0))) process :=
    (initial_law n).integrable_comp_of_integrable (seed_centered_integrable
      (one_div_pos.mpr (beta_pos _)).le _)
  have hp := (beta_pos _).trans_le (beta_le_envelope α
    (show 1 ≤ (n:ℝ≥0) by exact_mod_cast hn))
  have hj : Integrable (g ∘ units n) process := (units_law _).integrable_comp_of_integrable
    (integrable_cost n x (div_pos hz hp).le)
  have he : ∀ᵐ ξ ∂process, weight (z/2) α n x ξ ≤ f (ξ (0,(↑n:ℝ≥0))) +
      exp (2*speed) * g (units n ξ) := by
    filter_upwards [ordered n] with ξ hξ
    simpa only [f,g,NNReal.coe_natCast] using weight_le hz hz' α hn x hξ
  have hw : Integrable (weight (z/2) α n x) process := by
    apply (hi.add (hj.const_mul (exp (2*speed)))).mono'
      (measurable_weight _ _ _ _).aestronglyMeasurable
    filter_upwards [he] with ξ hξ
    rw [Real.norm_of_nonneg (show 0 ≤ weight (z/2) α n x ξ from (exp_pos _).le)]
    exact hξ
  refine ⟨hw,(integral_mono_ae hw (hi.add (hj.const_mul (exp (2*speed)))) he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul _),integral_const_mul]
  simp only [Function.comp_apply]
  rw [integral_preserving (initial_law n) hf,integral_preserving (units_law n) hg]
  exact add_le_add (seed_cost_mgf (by positivity)) (mul_le_mul_of_nonneg_left h (exp_pos _).le)

/-- Proposition 17.1, uniformly in the exponent and on a wider endpoint interval. -/
theorem pressure :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ α : ℝ, 45/100 ≤ α → α ≤ 1/2 →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℤ, |(x:ℝ)| ≤ radius α n / 4 + 8 →
        Integrable (weight c α n x) process ∧ (∫ ξ, weight c α n x ξ ∂process) ≤ C := by
  obtain ⟨z,M,hz,hz',hM,he⟩ := grid_exponential
  exact ⟨z/2,exp 1 + exp (2*speed)*M,by positivity,by positivity,
    fun α hα hα' n hn x hx => estimate hz hz' hn (he α hα hα' n hn x hx)⟩

end

end KPZ.EndpointMoments
