module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

def test (τ : Time) (p y : Fin m → ℝ) (w : Pair) : Line × (Fin m → ℝ) :=
  (w.1,fun i => Profiles.evolve τ (addDrift (linearDrift (p i)) w) (y i))

@[fun_prop] theorem measurable_test (τ : Time) (p y : Fin m → ℝ) : Measurable (test τ p y) :=
  measurable_fst.prodMk (Measurable.of_eval fun _ => (ContinuousMap.measurable_eval _).comp
    ((measurable_evolve τ).comp (continuous_addDrift _).measurable))

def Agreement (σ : LineLaw) (P Q : FieldLaw) : Prop :=
  ∀ (τ : Time) (m : ℕ) (p y : Fin m → ℝ),
    IdentDistrib (test τ p y) (test τ p y) (σ.prod P : Measure Pair) (σ.prod Q)

end
end KPZ.Reconstruction
