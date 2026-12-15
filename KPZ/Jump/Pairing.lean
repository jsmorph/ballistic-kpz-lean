module

public import KPZ.Drift.Normalized

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

def character {m : ℕ} (l : ℝ) (β : Fin m → ℝ) (x : ℝ) (y : Fin m → ℝ) : ℂ :=
  Complex.exp (↑(l*x + ∑ i, β i * y i) * Complex.I)

abbrev Triple := Pair × (Passage × Passage)

def integrand {m : ℕ} (τ s t : Time) (l : ℝ) (β z : Fin m → ℝ) (W : ℝ) (w : Triple) :=
  character l β (Profiles.evolve t (Profiles.evolve τ w.1,w.2.2) 0)
    (fun i => -Profiles.evolve s (-w.1.1,w.2.1) (z i+W))

def pairing {m : ℕ} (σ : LineLaw) (νstep νpast νfuture : FieldLaw)
    (ρ : ProbabilityMeasure ℝ) (τ s t : Time) (l : ℝ) (β z : Fin m → ℝ) :=
  ∫ W, ∫ w, integrand τ s t l β z W w
      ∂((σ.prod νstep).prod (νpast.prod νfuture) : Measure Triple)
    ∂(ρ : Measure ℝ)

def Averaging (ρ : ProbabilityMeasure ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ (∀ᵐ x ∂(ρ : Measure ℝ), |x| ≤ C) ∧
    ∀ x y : ℝ, x ≤ y → (ρ : Measure ℝ).real (Icc x y) ≤ C*(y-x)

@[simp] theorem norm_character {m : ℕ} (l : ℝ) (β : Fin m → ℝ) (x : ℝ) (y : Fin m → ℝ) :
    ‖character l β x y‖ = 1 := by rw [character,Complex.norm_exp_ofReal_mul_I]

@[simp] theorem norm_integrand {m : ℕ} (τ s t : Time) (l : ℝ) (β z : Fin m → ℝ)
    (W : ℝ) (w : Triple) : ‖integrand τ s t l β z W w‖ = 1 := norm_character _ _ _ _

@[fun_prop] theorem continuous_character {m : ℕ} (l : ℝ) (β : Fin m → ℝ) :
    Continuous (Function.uncurry (character l β)) := by
  unfold Function.uncurry character
  fun_prop

@[fun_prop] theorem measurable_integrand {m : ℕ} (τ s t : Time) (l : ℝ) (β z : Fin m → ℝ) :
    Measurable (Function.uncurry (integrand τ s t l β z)) := by
  refine (continuous_character l β).measurable.comp (f := fun z' : ℝ × Triple =>
    (Profiles.evolve t (Profiles.evolve τ z'.2.1,z'.2.2.2) 0,
      fun i => -Profiles.evolve s (-z'.2.1.1,z'.2.2.1) (z i+z'.1))) ?_
  apply Measurable.prodMk
  · exact (continuous_eval_const (F := Line) 0).measurable.comp
      ((measurable_evolve t).comp (((measurable_evolve τ).comp
        (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  apply Measurable.of_eval
  intro i
  have he : Continuous (fun x : Line × ℝ => x.1 x.2) := continuous_fst.eval continuous_snd
  exact (he.measurable.comp (((measurable_evolve s).comp
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).neg.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
    (measurable_const.add measurable_fst))).neg

def Averaged (σ : LineLaw) (P Q : FieldLaw) : Prop :=
  ∀ {m : ℕ} (l : ℝ) (β z : Fin m → ℝ), l + ∑ i, β i = 0 →
    ∀ ρ : ProbabilityMeasure ℝ, Averaging ρ →
    ∀ a b : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ τ s t : Time, τ.val ≤ η → s.val ∈ Icc a b → t.val ∈ Icc a b →
        ‖pairing σ P Q P ρ τ s t l β z - pairing σ Q Q P ρ τ s t l β z‖ ≤ ε*τ.val

end
end KPZ.Jump
