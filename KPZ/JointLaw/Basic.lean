module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.JointLaw

open MeasureTheory Filter Set Profiles Drift Intrinsic KPZDirectedLandscape Comparison.Endpoint
noncomputable section

def LocalAgreement (s t : Time) (p q y u h : ℝ) (w : Pair × Passage) : Prop :=
  let H := TiltLaw.output s (linearDrift p) w.1
  let K := TiltLaw.output s (linearDrift q) w.1
  let G (x : ℝ) := fieldAt w.2 0 t.val t.property x y
  ∀ z : ℝ, |z| ≤ u → (∀ x : ℝ, |x-z| ≤ 1 → H x + G x ≤ H z + G z + u*h) →
    ∀ x₁ x₂ : ℝ, |x₁-z| ≤ 10*u*h^2 → |x₂-z| ≤ 10*u*h^2 →
      K x₁ - H x₁ = K x₂ - H x₂

def BranchBound (σ : LineLaw) (Q P : FieldLaw) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᶠ m : ℕ in atTop, ∀ᶠ u : ℝ in atTop,
    ∀ s t : Time, s.val ∈ Icc a b → t.val ∈ Icc a b →
      ∀ p q y : ℝ, |p| ≤ u → |q| ≤ u → |y| ≤ u → p ≤ q →
        Except ((σ.prod Q).prod P : Measure (Pair × Passage)) (1/u^(m+5))
          (LocalAgreement s t p q y u (1/u^m))

end
end KPZ.JointLaw
