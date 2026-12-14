module

public import KPZ.Road.Bit
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace KPZ.Road

open MeasureTheory Real ProbabilityTheory Penalty
open scoped NNReal ENNReal
noncomputable section

variable {Λ : ℕ} {F : Inputs → ℝ} {S : Finset Point}

def occupied (p : Point) (ω : Inputs) : ℝ := if bit p ω then 1 else 0

@[fun_prop] theorem measurable_occupied (p : Point) : Measurable (occupied p) :=
  Measurable.ite ((measurableSet_singleton true).preimage (measurable_bit p))
    measurable_const measurable_const

theorem occupied_mean (Λ : ℕ) (p : Point) : ∫ ω, occupied p ω ∂inputs Λ = density Λ := by
  have hm : MeasurableSet {ω | bit p ω = true} :=
    (measurableSet_singleton true).preimage (measurable_bit p)
  rw [← bit_one Λ p,← integral_indicator_one hm]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp [occupied,Set.indicator]

theorem occupied_lp (Λ : ℕ) (p : Point) : MemLp (occupied p) 2 (inputs Λ) := by
  refine MemLp.of_bound (measurable_occupied p).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  unfold occupied
  split <;> simp

theorem variance_occupied (Λ : ℕ) (S : Finset Point) :
    Var[∑ p ∈ S, occupied p; inputs Λ] ≤ S.card * density Λ := by
  have hi : iIndepFun occupied (inputs Λ) :=
    (bit_independent Λ).comp (fun _ b => if b then (1:ℝ) else 0) (fun _ => .of_discrete)
  rw [IndepFun.variance_sum (fun p _ => occupied_lp Λ p) (fun _ _ _ _ h => hi.indepFun h)]
  calc
    _ ≤ ∑ _p ∈ S, density Λ := by
      refine Finset.sum_le_sum fun p _ => ?_
      apply (variance_le_expectation_sq (measurable_occupied p).aestronglyMeasurable).trans
      have he : (occupied p)^2 = occupied p := by
        funext ω
        rw [Pi.pow_apply,occupied]
        split <;> norm_num
      rw [he,occupied_mean]
    _ = _ := by simp

def influence (F : Inputs → ℝ) (p : Point) (ω : Inputs) :=
  F (setBit p true ω) - F ω

theorem bounded_lp (Λ : ℕ) (hF : Measurable F) (hr : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) :
    MemLp F 2 (inputs Λ) := by
  refine MemLp.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hr ω).1]
  exact (hr ω).2

theorem influence_integrable (Λ : ℕ) (hF : Measurable F) (hr : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1)
    (p : Point) : Integrable (influence F p) (inputs Λ) := by
  have h₁ := bounded_lp Λ (hF.comp (measurable_setBit p true)) (fun ω => hr _)
  exact (h₁.sub (bounded_lp Λ hF hr)).integrable (by norm_num)

theorem covariance_bit (Λ : ℕ) (hF : Measurable F) (hr : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1)
    (p : Point) :
    cov[occupied p, F; inputs Λ] = density Λ * ∫ ω, influence F p ω ∂inputs Λ := by
  let G := F ∘ setBit p true
  have hm : Measurable G := hF.comp (measurable_setBit p true)
  have hi : IndepFun (occupied p) G (inputs Λ) :=
    (bit_indep_setBit Λ p true).comp (φ := fun b : Bool => if b then (1:ℝ) else 0)
      Measurable.of_discrete hF
  have he : occupied p * F = occupied p * G := by
    funext ω
    simp only [Pi.mul_apply,occupied]
    split
    next h => rw [show G ω = F ω from congrArg F (setBit_same h)]
    simp
  have hg := (bounded_lp Λ hm (fun ω => hr _)).integrable (by norm_num)
  have hf := (bounded_lp Λ hF hr).integrable (by norm_num)
  rw [covariance_eq_sub (occupied_lp Λ p) (bounded_lp Λ hF hr),he,
    hi.integral_mul_eq_mul_integral (measurable_occupied p).aestronglyMeasurable
      hm.aestronglyMeasurable,occupied_mean]
  change _ = density Λ * ∫ ω, G ω - F ω ∂inputs Λ
  rw [integral_sub hg hf,mul_sub]

theorem covariance_count (Λ : ℕ) (hF : Measurable F) (hr : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1)
    (S : Finset Point) :
    cov[∑ p ∈ S, occupied p, F; inputs Λ] =
      density Λ * ∫ ω, ∑ p ∈ S, influence F p ω ∂inputs Λ := by
  rw [covariance_sum_left' (fun p _ => occupied_lp Λ p) (bounded_lp Λ hF hr),
    integral_finsetSum _ (fun p _ => influence_integrable Λ hF hr p),Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => covariance_bit Λ hF hr p

end
end KPZ.Road
