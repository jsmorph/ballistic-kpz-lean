module

public import KPZ.Drift.Basic

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

def linearDrift (p : ℝ) : Line := ⟨fun x => p*x,by fun_prop⟩

@[simp] theorem linearDrift_apply (p x : ℝ) : linearDrift p x = p*x := rfl

@[simp] theorem linearDrift_zero : linearDrift 0 = 0 := by ext; simp

theorem linearDrift_lipschitz (hp : |p| ≤ A) : LipschitzWith A (linearDrift p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,linearDrift_apply,linearDrift_apply,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

def LinearCurrent (σ : LineLaw) (ν : FieldLaw) (j : ℝ → ℝ) : Prop :=
  ∀ τ : Time, ∀ p : ℝ,
    (∫ w, gain τ (linearDrift p) 0 w ∂(σ.prod ν : Measure Pair)) = τ.val*j p

end
end KPZ.Drift
