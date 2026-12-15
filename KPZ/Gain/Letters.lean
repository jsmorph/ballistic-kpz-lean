module

public import KPZ.Gain.Marginal
public import KPZ.Gain.Selection

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

open CurvatureVariance.Infra.Entropy

variable {B H : Type*} {X : B ⊕ H → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

abbrev Symbols (X : B ⊕ H → Type*) := ∀ b, X (.inl b)

abbrev alphabet (μ : ∀ i, Measure (X i)) (b : B) := μ (.inl b)

def letters (x : ∀ i, X i) : Symbols X := fun b => x (.inl b)

def hide (s : Finset B) : Set (B ⊕ H) := {i | Sum.elim (· ∈ s) (fun _ => True) i}

@[simp] theorem left_hidden {b : B} {s : Finset B} :
    (Sum.inl b : B ⊕ H) ∈ hide s ↔ b ∈ s := Iff.rfl

@[simp] theorem right_hidden (h : H) (s : Finset B) :
    (Sum.inr h : B ⊕ H) ∈ hide s := trivial

theorem hide_union [DecidableEq B] (s t : Finset B) :
    hide (s ∪ t) = (hide s ∪ hide t : Set (B ⊕ H)) := by
  ext i
  cases i <;> simp

theorem hide_insert [DecidableEq B] (s : Finset B) (b : B) :
    hide (insert b s) = (hide s ∪ {Sum.inl b} : Set (B ⊕ H)) := by
  ext i
  cases i <;> simp

open Classical in
def mask (s : Finset B) (u : Symbols X) (y : ∀ i, X i) : (∀ i, X i) :=
  fun i => match i with
    | .inl b => if b ∈ s then y (.inl b) else u b
    | .inr h => y (.inr h)

def average (s : Finset B) (F : (∀ i, X i) → ℝ) (u : Symbols X) : ℝ :=
  ∫ y, F (mask s u y) ∂Measure.infinitePi μ

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem average_letters (s : Finset B) (F : (∀ i, X i) → ℝ) :
    average μ s F ∘ letters = integrateOut μ (hide s) F := by
  funext x
  have he : ∀ y, mask s (letters x) y = splice (hide s) x y := by
    intro y
    funext i
    cases i with
    | inl b => by_cases hb : b ∈ s <;> simp [letters, mask, splice, hb]
    | inr h => simp [mask, splice]
  simp only [Function.comp_apply, average, he, integrateOut]

variable [Fintype B] [Fintype H]

theorem letters_law :
    MeasurePreserving letters (Measure.infinitePi μ) (Measure.pi (alphabet μ)) := by
  rw [Measure.infinitePi_eq_pi]
  exact measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi μ)

variable [∀ b, Fintype (X (.inl b))] [∀ b, MeasurableSingletonClass (X (.inl b))]

theorem variance_average (s : Finset B) (F : (∀ i, X i) → ℝ) :
    variance (average μ s F) (Measure.pi (alphabet μ)) =
      variance (integrateOut μ (hide s) F) (Measure.infinitePi μ) := by
  rw [← average_letters, ← variance_map (measurable_of_finite _).aemeasurable
    (letters_law μ).measurable.aemeasurable, (letters_law μ).map_eq]

theorem erase_letters (s : Finset B) (f : Symbols X → ℝ) :
    erase (alphabet μ) s f ∘ letters = integrateOut μ (hide s) (f ∘ letters) := by
  funext x
  have he (y : ∀ i, X i) : letters (splice (hide s) x y) = splice (s : Set B) (letters x) (letters y) := by
    funext b
    by_cases hb : b ∈ s <;> simp [letters, splice, hb]
  simp only [erase, integrateOut, Function.comp_apply, he, Measure.infinitePi_eq_pi (alphabet μ)]
  exact (integral_preserving (letters_law μ)
    (measurable_of_finite fun z => f (splice (s : Set B) (letters x) z))).symm

end
end KPZ.Gain
