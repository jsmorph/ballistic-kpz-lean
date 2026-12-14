module

public import KPZ.Entropy.Permutations

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice Entropy MeasureTheory ProbabilityTheory
noncomputable section

open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A B C M : ℝ} {s : Finset ι}

variable {R D L b n : ℕ} {z : Point} {x : ι → Point}
  {e : ι → Junction.Class R → Point ≃ Point}

def bestTotal (Z : Point → Ω → ℝ) (R b L D : ℕ) (A : ℝ) (z : Point)
    (hs : s.Nonempty) (e : ι → Junction.Class R → Point ≃ Point) (x : ι → Point) (n : ℕ)
    (ω : Ω) :=
  b * ∑ i, bestAllowance (grid Z i) D A (shrink R z) (2*L) hs (fun j => e j i) x n ω

omit [MeasurableSpace Ω] in
theorem le_bestTotal (hs : s.Nonempty) {j : ι} (hj : j ∈ s) (ω : Ω) :
    total Z R b L D A z (e j) (x j) n ω ≤ bestTotal Z R b L D A z hs e x n ω := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
  apply Finset.sum_le_sum
  intro i _
  apply add_le_add_left
  exact Finset.le_sup' (offers (grid Z i) (fun j => e j i) x n) hj ω

theorem bestTotal_mean (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hA : 0 < A) (hB : 0 < B) (b D : ℕ) (z : Point) (L : ℕ)
    (hs : s.Nonempty) (e : ι → Junction.Class R → Point ≃ Point) (x : ι → Point) (n : ℕ) :
    Integrable (bestTotal Z R b L D A z hs e x n) μ ∧
    (∫ ω, bestTotal Z R b L D A z hs e x n ω ∂μ) ≤
      totalBound R b D C M A L n + factor R b * (B * Real.log s.card) := by
  have hi (i) := (h i).best_mean hA hB D (shrink R z) (2*L) hs (fun j => e j i) x n
  unfold bestTotal
  refine ⟨(integrable_finsetSum _ (fun i _ => (hi i).1)).const_mul (b:ℝ),?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hi i).1),totalBound,← mul_add]
  exact total_le (fun i => (hi i).2) b

end
end KPZ.Savings
