module

public import KPZ.Gain.Erase

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem select (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {L : ℝ} (hL : 0 < L)
    (f : (∀ i, X i) → ℝ) :
    ∃ s : Finset ι, (∑ i ∈ s, p i) ≤ variance f (Measure.pi μ) / L ∧
      ∀ i, (∫ x, diff μ i (erase μ s f) x ^ 2 ∂Measure.pi μ) ≤ L * p i := by
  obtain ⟨s, hs⟩ := Finite.exists_min fun s : Finset ι =>
    variance (erase μ s f) (Measure.pi μ) + L * ∑ i ∈ s, p i
  refine ⟨s, (le_div_iff₀ hL).2 ?_, fun i => ?_⟩
  · have h := hs ∅
    simp only [erase_empty, Finset.sum_empty, mul_zero, add_zero] at h
    rw [mul_comm]
    exact (le_add_of_nonneg_left (variance_nonneg _ _)).trans h
  · rw [diff_sq]
    by_cases hi : i ∈ s
    · rw [Finset.insert_eq_of_mem hi, sub_self]
      exact mul_nonneg hL.le (hp i)
    have h := hs (insert i s)
    rw [Finset.sum_insert hi, mul_add] at h
    linarith only [h]

theorem erase_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {L α k : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hα' : α ≤ 1)
    (ha : ∀ i (x : X i), μ i {x} = 0 ∨ ENNReal.ofReal α ≤ μ i {x})
    (hk : 0 < k) (f : (∀ i, X i) → ℝ) :
    ∃ s : Finset ι, (∑ i ∈ s, p i) ≤ variance f (Measure.pi μ) / L ∧
      variance (erase μ s f) (Measure.pi μ) ≤
        exp k * influences μ f + (4 / α) * (L * ∑ i, p i) / k := by
  obtain ⟨s, hs, he⟩ := select μ p hp hL f
  refine ⟨s, hs, (variance_bound μ hα hα' ha hk _).trans ?_⟩
  refine add_le_add (mul_le_mul_of_nonneg_left (influences_le μ f s) (exp_pos _).le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he i

end
end KPZ.Gain
