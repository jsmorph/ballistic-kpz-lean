module

public import KPZ.Savings.Grid

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice
noncomputable section

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {D L : ℕ} {k z : Point} {A B M : ℝ}

variable {C : ℝ}

def collisions (Z : Point → Ω → ℝ) (D : ℕ) (A : ℝ) (z : Point) (L : ℕ) (ω : Ω) :=
  ∑ k ∈ offsets D, bestList z L 1 (fun y => Lattice.high A (pair k Z y ω))

def pairRate (D : ℕ) (M : ℝ) := 96*(D+1:ℝ)^2*|M|+1

def collisionRate (D : ℕ) (M : ℝ) := (offsets D).card * pairRate D M

theorem collisionRate_nonneg (D : ℕ) (M : ℝ) : 0 ≤ collisionRate D M := by
  unfold collisionRate pairRate
  positivity

private theorem sum_rate {f : Point → ℝ}
    (h : ∀ k ∈ offsets D, f k ≤ pairRate D M * (L+1) / A) :
    ∑ k ∈ offsets D, f k ≤ collisionRate D M * (L+1) / A := by
  apply (Finset.sum_le_card_nsmul _ _ _ h).trans
  rw [nsmul_eq_mul,collisionRate]
  exact le_of_eq (by ring)

theorem collisions_mean (hi : iIndepFun Z μ) (hm : ∀ x, Measurable (Z x))
    (ht : ∀ x u, 0 < u → μ.real {ω | u ≤ Z x ω} ≤ M/u^2)
    (hA : 0 < A) (D : ℕ) (z : Point) (L : ℕ) :
    Integrable (collisions Z D A z L) μ ∧
    ∫ ω, collisions Z D A z L ω ∂μ ≤ collisionRate D M * (L+1) / A := by
  have he (k : Point) (hk : k ∈ offsets D) := pair_sparse hi hm
    (mem_offsets.mp hk).2 (mem_offsets.mp hk).1 ht hA z L
  have hi := fun k hk => (he k hk).1
  unfold collisions
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine sum_rate fun k hk => (he k hk).2.trans ?_
  apply div_le_div_of_nonneg_right _ hA.le
  unfold pairRate
  have hu : 0 ≤ (D+1:ℝ)^2*((L:ℝ)+1)*|M| := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) L]

theorem Grid.collisions_eventual (h : Grid μ Z B C M) (hA : 0 < A) (D : ℕ) (z : Point) :
    ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop, collisions Z D A z L ω ≤ collisionRate D M*(L+1)/A := by
  have he : ∀ᵐ ω ∂μ, ∀ᶠ L : ℕ in atTop, ∀ k ∈ offsets D,
      bestList z L 1 (fun y => Lattice.high A (pair k Z y ω)) ≤ pairRate D M*(L+1)/A := by
    simp only [eventually_all_finset]
    intro k hk
    exact pair_eventual h.independent h.measurable (fun _ _ => (h.bounded _ _).2)
      (mem_offsets.mp hk).2 (mem_offsets.mp hk).1 h.tail hA z
  filter_upwards [he] with ω hh
  filter_upwards [hh] with L hl
  exact sum_rate hl

end
end KPZ.Savings
