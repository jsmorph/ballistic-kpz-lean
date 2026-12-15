module

public import KPZ.Jump.Transform

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X₀ : Ω → ℝ}

def expCost := exp 1 * exp 1

theorem expCost_pos : 0 < expCost := by unfold expCost;positivity

theorem increment_weight (h : Brownian.Law σ 2) (ν : FieldLaw)
    (hab : a < b) (hd : b-a ≤ 1) (hl : |l| ≤ 1/2) (τ : Time) :
    NormBound (σ.prod ν : Measure Pair) (fun w => exp (l*bridge τ a b w)) 2 expCost := by
  have hp : |2*l| ≤ 1 := by rw [abs_mul];norm_num;linarith
  have h₀ := density_norm h ν hab (lt_add_one b) hd (by simp) hp (by norm_num : |(0:ℝ)| ≤ 1)
  have hf : MeasurePreserving Prod.fst (σ.prod ν : Measure Pair) σ := measurePreserving_fst
  let G w := exp (l*clip (gain τ 0 b w) + l^2*(b-a))
  have hg : Test (exp 1) G := by
    refine ⟨(measurable_const.mul (continuous_clip.measurable.comp
      (measurable_gain _ _ _)) |>.add measurable_const).exp,fun w => ?_⟩
    have h₁ := mul_le_mul hl (clip_bound (gain τ 0 b w)) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hd (sq_nonneg l)
    have h₃ := sq_le_sq.mpr (hl.trans (le_abs_self _))
    unfold G
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    linarith only [(abs_le.mp h₁).2,h₂,h₃]
  apply (norm_weight (h₀.comp hf) hg (exp_pos _).le).congr
  filter_upwards with w
  simp only [Function.comp_apply,energy,bridge,G,← exp_add]
  congr 1
  ring

structure Exponential (μ : Measure Ω) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  moment : NormBound μ (fun w => exp (|X w|/2)) 2 (2*expCost)

theorem exponential (h : Brownian.Law σ 2) (ν : FieldLaw)
    (hab : a < b) (hd : b-a ≤ 1) (τ : Time) :
    Exponential (σ.prod ν : Measure Pair) (bridge τ a b) := by
  have h₁ := increment_weight h ν hab hd (by norm_num : |(1:ℝ)/2| ≤ 1/2) τ
  have h₂ := increment_weight h ν hab hd (by norm_num : |-(1:ℝ)/2| ≤ 1/2) τ
  refine ⟨measurable_bridge _ _ _,?_⟩
  rw [two_mul]
  apply (h₁.add h₂ (by norm_num)).mono_ae
    (((continuous_abs.measurable.comp (measurable_bridge τ a b)).div_const _).exp.aestronglyMeasurable)
  filter_upwards with w
  simp only [Function.comp_apply,Pi.add_apply,abs_of_pos (exp_pos _),abs_of_pos (add_pos (exp_pos _) (exp_pos _))]
  rcases le_total 0 (bridge τ a b w) with h|h
  · rw [abs_of_nonneg h,one_div,inv_mul_eq_div]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,show -(1:ℝ)/2 * bridge τ a b w = -bridge τ a b w/2 by ring]
  exact le_add_of_nonneg_left (exp_pos _).le

def momentCost (k : ℕ) := (k.factorial:ℝ) * (4:ℝ)^k

theorem momentCost_pos (k : ℕ) : 0 < momentCost k := by unfold momentCost;positivity

theorem pow_exp (k : ℕ) (x : ℝ) : |x|^k ≤ momentCost k * exp (|x|/4) := by
  have he := Real.pow_div_factorial_le_exp (|x|/4) (by positivity) k
  rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by unfold momentCost;ring)

theorem Exponential.norm (h : Exponential μ X₀) (k : ℕ) :
    NormBound μ (fun w => X₀ w^k) 2 (momentCost k * (2*expCost)) := by
  apply (h.moment.const_mul (momentCost_pos k).le).mono_ae (h.measurable.pow_const k).aestronglyMeasurable
  filter_upwards with w
  rw [abs_pow,abs_of_pos (mul_pos (momentCost_pos k) (exp_pos _))]
  exact (pow_exp _ _).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [abs_nonneg (X₀ w)])) (momentCost_pos _).le)

end
end KPZ.Jump
