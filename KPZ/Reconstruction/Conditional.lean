module

public import KPZ.Reconstruction.Basic
public import KPZ.Flat.PeakLimit
public import KPZ.Stationary.Order
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

open scoped ProbabilityTheory

def output (τ : Time) (p y : Fin m → ℝ) (f : Line) (F : Passage) :=
  (test τ p y (f,F)).2

@[fun_prop] theorem measurable_output (τ : Time) (p y : Fin m → ℝ) (f : Line) :
    Measurable (output τ p y f) :=
  measurable_snd.comp ((measurable_test τ p y).comp (measurable_const.prodMk measurable_id))

def conditional (τ : Time) (p y : Fin m → ℝ) (P : FieldLaw) : Kernel Line (Fin m → ℝ) :=
  (Kernel.id ×ₖ Kernel.const Line (P : Measure Passage)).map (Prod.snd ∘ test τ p y)

instance (τ : Time) (p y : Fin m → ℝ) (P : FieldLaw) :
    IsMarkovKernel (conditional τ p y P) :=
  Kernel.IsMarkovKernel.map _ (measurable_snd.comp (measurable_test τ p y))

theorem conditional_eq (τ : Time) (p y : Fin m → ℝ) (P : FieldLaw) (f : Line) :
    conditional τ p y P f = (P : Measure Passage).map (output τ p y f) := by
  have hm := measurable_snd.comp (measurable_test τ p y)
  rw [conditional,Kernel.map_apply _ hm,Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map hm (by fun_prop)]
  rfl

theorem test_law (τ : Time) (p y : Fin m → ℝ) (σ : LineLaw) (P : FieldLaw) :
    (σ.prod P : Measure Pair).map (test τ p y) = (σ : Measure Line) ⊗ₘ conditional τ p y P := by
  ext S hS
  rw [ProbabilityMeasure.toMeasure_prod,Measure.map_apply (measurable_test τ p y) hS,
    Measure.prod_apply ((measurable_test τ p y) hS),Measure.compProd_apply hS]
  refine lintegral_congr fun f => ?_
  rw [conditional_eq,Measure.map_apply (measurable_output τ p y f)
    ((show Measurable (Prod.mk f : (Fin m → ℝ) → Line × (Fin m → ℝ)) from by fun_prop) hS)]
  rfl

theorem Agreement.inputs (h : Agreement σ P Q) (τ : Time) (p y : Fin m → ℝ) :
    ∀ᵐ f ∂(σ : Measure Line),
      IdentDistrib (output τ p y f) (output τ p y f) (P : Measure Passage) (Q : Measure Passage) := by
  have he := (h τ m p y).map_eq
  rw [test_law,test_law] at he
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with f hf
  rw [conditional_eq,conditional_eq] at hf
  exact ⟨(measurable_output _ _ _ _).aemeasurable,(measurable_output _ _ _ _).aemeasurable,hf⟩

theorem identify {X : ℕ → Passage → Fin m → ℝ} {Y : Passage → Fin m → ℝ}
    (h : ∀ n, IdentDistrib (X n) (X n) (P : Measure Passage) (Q : Measure Passage))
    (hy : Measurable Y)
    (hp : ∀ᵐ F ∂(P : Measure Passage), Tendsto (fun n => X n F) atTop (𝓝 (Y F)))
    (hq : ∀ᵐ F ∂(Q : Measure Passage), Tendsto (fun n => X n F) atTop (𝓝 (Y F))) :
    IdentDistrib Y Y (P : Measure Passage) (Q : Measure Passage) := by
  have ht := tendstoInDistribution_of_ae_tendsto (l := atTop) (μ' := (P : Measure Passage))
    (fun n => (h n).aemeasurable_fst) hy.aemeasurable hp
  have hu := tendstoInDistribution_of_ae_tendsto (l := atTop) (μ' := (Q : Measure Passage))
    (fun n => (h n).aemeasurable_snd) hy.aemeasurable hq
  have he := tendsto_nhds_unique_of_eventuallyEq ht.tendsto hu.tendsto
    (Eventually.of_forall fun n => Subtype.ext (h n).map_eq)
  exact ⟨hy.aemeasurable,hy.aemeasurable,congrArg ProbabilityMeasure.toMeasure he⟩

end
end KPZ.Reconstruction
