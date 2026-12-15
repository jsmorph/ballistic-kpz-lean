module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]

abbrev Family (ι : Type) := Passage × (ι → Passage)

def enlarged (τ : Time) (R a b : ℝ) :=
  Icc (a - R * canonicalWidth τ) (b + R * canonicalWidth τ)

def Separated (τ : Time) (R : ℝ) (a b : ι → ℝ) : Prop :=
  Pairwise fun i j => Disjoint (enlarged τ R (a i) (b i)) (enlarged τ R (a j) (b j))

def Agree (a b : ι → ℝ) (L : ℝ) (τ : Time) (v : Family ι) : Prop :=
  ∀ i, ∀ y ∈ Icc (a i) (b i), ∀ x : ℝ, |x-y| ≤ L →
    fieldAt v.1 0 τ.val τ.property x y = fieldAt (v.2 i) 0 τ.val τ.property x y

def KernelBound (ν : FieldLaw) : Prop :=
  ∀ A q : ℝ, 1 ≤ A → 1 ≤ q → ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ (τ : Time) (u M R : ℝ), 1 ≤ u → 1 ≤ M → C*u^p ≤ R →
    ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ),
      (∀ i, a i ≤ b i) → (∀ i, b i ≤ a i + M*canonicalWidth τ) → Separated τ R a b →
    ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) ν ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι)) (Measure.pi fun _ => (ν : Measure Passage)) ∧
      Except (P : Measure (Family ι)) (C * Fintype.card ι * (M+1) * exp (-u))
        (Agree a b (A*u^q*canonicalWidth τ) τ)

def OutputBound (σ : LineLaw) (ν : FieldLaw) : Prop :=
  ∀ A T : ℝ≥0, ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ τ : Time, τ.val ≤ T → ∀ u M R : ℝ, 1 ≤ u → 1 ≤ M → C*u^p ≤ R →
    ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ),
      (∀ i, a i ≤ b i) → (∀ i, b i ≤ a i + M*canonicalWidth τ) → Separated τ R a b →
    ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) ν ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι)) (Measure.pi fun _ => (ν : Measure Passage)) ∧
      Except (σ.prod P : Measure (Line × Family ι)) (C * Fintype.card ι * (M+1) * exp (-u))
        (fun w => ∀ g : Line, LipschitzWith A g → ∀ i, ∀ y ∈ Icc (a i) (b i),
          Profiles.evolve τ (w.1+g,w.2.1) y =
            sSup (offer τ (w.1+g,w.2.2 i) y '' enlarged τ R (a i) (b i)))

end
end KPZ.Spatial
