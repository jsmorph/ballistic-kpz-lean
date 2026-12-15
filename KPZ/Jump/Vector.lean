module

public import KPZ.Jump.Pairing

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory

variable {n m : ℕ}

def vectorCharacter (α : Fin n → ℝ) (β : Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :=
  Complex.exp (↑((∑ j, α j * u j) + ∑ i, β i * v i) * Complex.I)

theorem vectorCharacter_sub {α : Fin n → ℝ} {β : Fin m → ℝ}
    (h : (∑ j, α j) + ∑ i, β i = 0)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (c : ℝ) :
    vectorCharacter α β (fun j => u j-c) (fun i => v i-c) = vectorCharacter α β u v := by
  simp only [vectorCharacter,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  congr 3
  linear_combination -c*h

def vectorIntegrand (τ s t : Time) (α x : Fin n → ℝ) (β z : Fin m → ℝ) (W : ℝ) (w : Triple) :=
  vectorCharacter α β (fun j => Profiles.evolve t (Profiles.evolve τ w.1,w.2.2) (x j))
    (fun i => -Profiles.evolve s (-w.1.1,w.2.1) (z i+W))

def pairingMany (σ : LineLaw) (νstep νpast νfuture : FieldLaw)
    (ρ : ProbabilityMeasure ℝ) (τ s t : Time) (α x : Fin n → ℝ) (β z : Fin m → ℝ) :=
  ∫ W, ∫ w, vectorIntegrand τ s t α x β z W w
      ∂((σ.prod νstep).prod (νpast.prod νfuture) : Measure Triple)
    ∂(ρ : Measure ℝ)

@[simp] theorem norm_vectorCharacter (α : Fin n → ℝ) (β : Fin m → ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    ‖vectorCharacter α β u v‖ = 1 := by rw [vectorCharacter,Complex.norm_exp_ofReal_mul_I]

@[simp] theorem norm_vectorIntegrand (τ s t : Time) (α x : Fin n → ℝ) (β z : Fin m → ℝ)
    (W : ℝ) (w : Triple) : ‖vectorIntegrand τ s t α x β z W w‖ = 1 :=
  norm_vectorCharacter _ _ _ _

@[fun_prop] theorem continuous_vectorCharacter (α : Fin n → ℝ) (β : Fin m → ℝ) :
    Continuous (Function.uncurry (vectorCharacter α β)) := by
  unfold Function.uncurry vectorCharacter
  fun_prop

@[fun_prop] theorem measurable_vectorIntegrand (τ s t : Time) (α x : Fin n → ℝ)
    (β z : Fin m → ℝ) : Measurable (Function.uncurry (vectorIntegrand τ s t α x β z)) := by
  refine (continuous_vectorCharacter α β).measurable.comp (f := fun w : ℝ × Triple =>
    (fun j => Profiles.evolve t (Profiles.evolve τ w.2.1,w.2.2.2) (x j),
      fun i => -Profiles.evolve s (-w.2.1.1,w.2.2.1) (z i+w.1))) ?_
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    exact (continuous_eval_const (F := Line) (x j)).measurable.comp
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

def AveragedMany (σ : LineLaw) (P Q : FieldLaw) : Prop :=
  ∀ {n m : ℕ} (α x : Fin n → ℝ) (β z : Fin m → ℝ), (∑ j, α j) + ∑ i, β i = 0 →
    ∀ ρ : ProbabilityMeasure ℝ, Averaging ρ →
    ∀ a b : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ τ s t : Time, τ.val ≤ η → s.val ∈ Icc a b → t.val ∈ Icc a b →
        ‖pairingMany σ P Q P ρ τ s t α x β z - pairingMany σ Q Q P ρ τ s t α x β z‖ ≤ ε*τ.val

end
end KPZ.Jump
