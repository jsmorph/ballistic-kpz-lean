module

public import KPZ.Drift.ZoomField
public import KPZ.Drift.ZoomPair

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

open ProbabilityTheory
variable {V : ℝ≥0}
open Intrinsic
variable {F : Passage} {s t : ℝ}

def canonicalHeight : Curve :=
  ⟨fun τ => τ.val^(1/3:ℝ),continuous_subtype_val.rpow_const
    (fun τ => Or.inl (ne_of_gt τ.property))⟩

def canonicalWidth : Curve :=
  ⟨fun τ => τ.val^(2/3:ℝ),continuous_subtype_val.rpow_const
    (fun τ => Or.inl (ne_of_gt τ.property))⟩

theorem canonicalHeight_pos (τ : Time) : 0 < canonicalHeight τ :=
  Real.rpow_pos_of_pos τ.property _

theorem canonicalWidth_pos (τ : Time) : 0 < canonicalWidth τ :=
  Real.rpow_pos_of_pos τ.property _

theorem canonicalWidth_sq (τ : Time) : canonicalWidth τ = canonicalHeight τ ^ 2 := by
  change τ.val^(2/3:ℝ) = (τ.val^(1/3:ℝ))^2
  rw [← Real.rpow_mul_natCast (le_of_lt τ.property)]
  congr 1
  norm_num

theorem canonicalHeight_cube (τ : Time) : canonicalHeight τ ^ 3 = τ.val := by
  change (τ.val^(1/3:ℝ))^3 = τ.val
  rw [← Real.rpow_mul_natCast (le_of_lt τ.property)]
  norm_num

def QuadraticShape (ν : FieldLaw) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ (τ : Time) (z r : ℝ), 1 ≤ r → Except (ν : Measure Passage)
      (C*exp (-r)) (ShapeAt canonicalHeight canonicalWidth squareCost ε C p τ z r)

def CurrentBound (σ : LineLaw) (ν : FieldLaw) : Prop :=
  ∀ A T : ℝ≥0, ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ τ : Time, τ.val ≤ T → ∀ z u : ℝ, 1 ≤ u →
    Except (σ.prod ν : Measure Pair) (C*exp (-u)) (fun w =>
      ∀ g : Line, LipschitzWith A g → ∀ y : ℝ, |y-z| ≤ canonicalWidth τ →
        Bound canonicalHeight canonicalWidth C p τ u (addDrift g w) y)

structure Normalized (σ : LineLaw) (ν : FieldLaw) : Prop where
  brownian : Brownian.Law σ 2
  field : Geodesics.Laws.Limit ν
  coercivity : ∃ η : ℝ, 0 < η ∧ ∀ᵐ F ∂(ν : Measure Passage), Geodesics.Free.Coercive η F
  shape : QuadraticShape ν
  stationary : ∀ τ p, MeasurePreserving (TiltLaw.advance τ p) (σ.prod ν : Measure Pair) σ
  current : LinearCurrent σ ν (fun p => p^2/4)
  bounds : CurrentBound σ ν

end
end KPZ.Drift
