module

public import KPZ.Gain.Estimate

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open scoped BigOperators

variable {I T : Type*} [Fintype T]
  {X : I → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i))
  (F : T → (∀ i, X i) → ℝ)

def across (x : ∀ i, X i) := 𝔼 m, F m x

def cost (S : Set I) := 𝔼 m, ∫ p, rise (F m) S p ^ 2 ∂double μ

def chance (S : Set I) (u : ℝ) := 𝔼 m, (double μ).real {p | u < rise (F m) S p}

theorem cost_nonneg (S : Set I) : 0 ≤ cost μ F S :=
  Finset.expect_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem chance_nonneg (S : Set I) (u : ℝ) : 0 ≤ chance μ F S u :=
  Finset.expect_nonneg fun _ _ => measureReal_nonneg

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem rise_square {f : (∀ i, X i) → ℝ}
    (hf : MemLp f 2 (Measure.infinitePi μ)) (S : Set I) : MemLp (rise f S) 2 (double μ) :=
  (change_memLp hf S).sup (memLp_const 0)

variable {μ F}

theorem measurable_across (hm : ∀ m, Measurable (F m)) : Measurable (across F) := by
  unfold across
  simp only [Finset.expect_eq_sum_div_card]
  exact (Finset.measurable_fun_sum Finset.univ (fun m _ => hm m)).div_const _

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem across_square (hf : ∀ m, MemLp (F m) 2 (Measure.infinitePi μ)) :
    MemLp (across F) 2 (Measure.infinitePi μ) := by
  unfold across
  simp only [Finset.expect_eq_sum_div_card, div_eq_mul_inv]
  exact (memLp_finsetSum Finset.univ (fun m _ => hf m)).mul_const _

omit [∀ i, MeasurableSpace (X i)] in
theorem rise_across (F : T → (∀ i, X i) → ℝ) (S : Set I) (p : (∀ i, X i) × (∀ i, X i)) :
    rise (across F) S p ≤ 𝔼 m, rise (F m) S p := by
  apply max_le
  · unfold change across
    rw [← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun m _ => le_max_left _ _
  exact Finset.expect_nonneg fun m _ => le_max_right _ _

variable [Nonempty T]

theorem expect_square (f : T → ℝ) : (𝔼 i, f i)^2 ≤ 𝔼 i, f i ^ 2 := by
  let a := 𝔼 i, f i
  have h := Finset.expect_le_expect (s := Finset.univ)
    (f := fun i => 2*a*f i-a^2) (g := fun i => f i^2)
    (fun i _ => by nlinarith only [sq_nonneg (f i-a)])
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_const
    Finset.univ_nonempty] at h
  unfold a at h
  linarith only [h]

theorem across_cost (hf : ∀ m, MemLp (F m) 2 (Measure.infinitePi μ)) (S : Set I) :
    (∫ p, rise (across F) S p ^ 2 ∂double μ) ≤ cost μ F S := by
  have hi : ∀ m, Integrable (fun p => rise (F m) S p ^ 2) (double μ) :=
    fun m => (rise_square μ (hf m) S).integrable_sq
  have h : Integrable (fun p => 𝔼 m, rise (F m) S p ^ 2) (double μ) := by
    simp only [Finset.expect_eq_sum_div_card]
    exact (integrable_finsetSum _ fun m _ => hi m).div_const _
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) h
    (ae_of_all _ fun p => (pow_le_pow_left₀ (le_max_right _ _) (rise_across F S p) 2).trans
      (expect_square _)))
  simp only [cost, Finset.expect_eq_sum_div_card, integral_div]
  rw [integral_finsetSum _ fun m _ => hi m]

end
end KPZ.Gain
