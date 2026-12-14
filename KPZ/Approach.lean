module

public import KPZ.StripBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

def approachFailure (b m R η : ℝ) (s j a : ℕ) (x : ℤ) (τ : ℝ≥0) :=
  {ω : Slice | ∃ y ∈ band x (R*s), ¬∃ k : ℕ, passageScore 0 y ω = ↑k ∧
    (profile b - m*b) * (a*(τ:ℝ)) - η*(j+1:ℝ)*s ≤ (k:ℝ) - m*y}

theorem measurable_approachFailure (b m R η : ℝ) (s j a : ℕ) (x : ℤ) (τ : ℝ≥0) :
    MeasurableSet (approachFailure b m R η s j a x τ) := by
  unfold approachFailure
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun y => ?_
  by_cases hy : y ∈ band x (R*s)
  case neg => simp [hy]
  simp only [hy,true_and]
  suffices h : MeasurableSet {ω : Slice | ∃ k : ℕ, passageScore 0 y ω = ↑k ∧
      (profile b - m*b) * (a*(τ:ℝ)) - η*(j+1:ℝ)*s ≤ (k:ℝ) - m*y} from h.compl
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    (passageScore_measurable 0 y k).inter (measurableSet_setOfPred.mpr measurable_const)

def HasApproach (b m R η : ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ s : ℕ in atTop, ∀ τ : ℝ≥0, 1/2 ≤ (τ : ℝ) → τ ≤ 1 →
    ∃ x : ℕ → ℤ,
      Pairwise (fun i j => 2*(R*s) < |((x i : ℝ) - b*τ*(D*s*(i+1) : ℕ)) -
        ((x j : ℝ) - b*τ*(D*s*(j+1) : ℕ))|) ∧
      ∀ j : ℕ, (clocks (↑(D*s*(j+1))*τ)).real
        (approachFailure b m R η s j (D*s*(j+1)) (x j) τ) ≤ 6/(s : ℝ)^6

end
end KPZ
