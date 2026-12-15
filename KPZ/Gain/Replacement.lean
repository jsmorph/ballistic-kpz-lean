module

public import KPZ.Gain.Projection
public import KPZ.Mean

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
  {F : (∀ i, X i) → ℝ}

abbrev double (μ : ∀ i, Measure (X i)) :=
  (Measure.infinitePi μ).prod (Measure.infinitePi μ)

abbrev fresh (s : Set I) (p : (∀ i, X i) × (∀ i, X i)) :=
  splice s p.1 p.2

def swap (s : Set I) (p : (∀ i, X i) × (∀ i, X i)) :=
  (fresh s p, fresh s p.swap)

theorem swap_law (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (s : Set I) :
    MeasurePreserving (swap s) (double μ) (double μ) := by
  exact (CurvatureVariance.Infra.EfronStein.measurePreserving_swap_outside μ s).comp
    Measure.measurePreserving_swap

omit [∀ i, MeasurableSpace (X i)] in
@[simp] theorem fresh_swap (s : Set I) (p : (∀ i, X i) × (∀ i, X i)) :
    fresh s (swap s p) = p.1 := by
  funext i
  by_cases h : i ∈ s <;> simp [swap, fresh, splice, h]

def change (F : (∀ i, X i) → ℝ) (s : Set I) (p : (∀ i, X i) × (∀ i, X i)) :=
  F (fresh s p) - F p.1

theorem measurable_change (hm : Measurable F) (s : Set I) : Measurable (change F s) :=
  (hm.comp (measurable_splice s)).sub (hm.comp measurable_fst)

theorem change_memLp (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    MemLp (change F s) 2 (double μ) :=
  (hf.comp_measurePreserving (measurePreserving_splice μ s)).sub
    (hf.comp_measurePreserving measurePreserving_fst)

omit [∀ i, MeasurableSpace (X i)] in
theorem change_swap (F : (∀ i, X i) → ℝ) (s : Set I) (p : (∀ i, X i) × (∀ i, X i)) :
    change F s (swap s p) = -change F s p := by
  unfold change
  rw [fresh_swap, neg_sub]
  rfl

theorem cost_product (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    (∫ p, F (fresh s p) * F p.1 ∂double μ) =
      ∫ x, integrateOut μ s F x ^ 2 ∂Measure.infinitePi μ := by
  have h : Integrable (fun p => F (fresh s p) * F p.1) (double μ) :=
    MemLp.integrable_mul (hf.comp_measurePreserving (measurePreserving_splice μ s))
      (hf.comp_measurePreserving measurePreserving_fst)
  unfold double at *
  rw [integral_prod _ h]
  simp only [fresh, integral_mul_const]
  have he := integral_mul_integrateOut_of_subset (Set.empty_subset s) hf
  rw [average_empty] at he
  exact he

theorem loss_change (hm : Measurable F) (hf : MemLp F 2 (Measure.infinitePi μ)) (s : Set I) :
    (∫ p, change F s p ^ 2 ∂double μ) = 2 * loss μ F s := by
  have h₁ := hf.comp_measurePreserving (measurePreserving_splice μ s)
  have h₂ : MemLp (fun p => F p.1) 2 (double μ) := hf.comp_measurePreserving measurePreserving_fst
  have hi : Integrable (fun p => F (fresh s p) ^ 2) (double μ) := h₁.integrable_sq
  have hj : Integrable (fun p => 2 * (F (fresh s p) * F p.1)) (double μ) :=
    (MemLp.integrable_mul h₁ h₂).const_mul 2
  have hk : Integrable (fun p => F p.1 ^ 2) (double μ) := h₂.integrable_sq
  have he : (fun p => change F s p ^ 2) =
      fun p => F (fresh s p) ^ 2 - 2 * (F (fresh s p) * F p.1) + F p.1 ^ 2 := by
    funext p
    unfold change
    ring
  rw [he, integral_add (f := fun p => F (fresh s p) ^ 2 - 2 * (F (fresh s p) * F p.1))
    (hi.sub hj) hk, integral_sub hi hj, integral_const_mul, cost_product hf]
  have hq : Measurable (fun x => F x ^ 2) := hm.pow_const 2
  have hr : MeasurePreserving Prod.fst (double μ) (Measure.infinitePi μ) := measurePreserving_fst
  have hp : MeasurePreserving (fresh s) (double μ) (Measure.infinitePi μ) :=
    measurePreserving_splice μ s
  rw [integral_preserving hp hq, integral_preserving hr hq,
    loss, variance_eq_sub hf, variance_eq_sub (memLp_integrateOut hf),
    integral_integrateOut (hf.integrable one_le_two)]
  simp only [Pi.pow_apply]
  ring

end
end KPZ.Gain
