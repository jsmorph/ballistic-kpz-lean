module

public import KPZ.Flat.SmallBall
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open scoped ProbabilityTheory

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time}

def terminal (τ : Time) (w : Pair) := Profiles.evolve τ w 0

def joint (τ : Time) (w : Pair) := (w.1,terminal τ w)

def output (τ : Time) (f : Line) (K : Passage) := terminal τ (f,K)

@[fun_prop] theorem measurable_terminal (τ : Time) : Measurable (terminal τ) :=
  (ContinuousMap.measurable_eval _).comp (measurable_evolve _)

@[fun_prop] theorem measurable_joint (τ : Time) : Measurable (joint τ) :=
  measurable_fst.prodMk (measurable_terminal τ)

@[fun_prop] theorem measurable_output (τ : Time) (f : Line) : Measurable (output τ f) :=
  (measurable_terminal τ).comp (measurable_const.prodMk measurable_id)

def transition (τ : Time) (ν : FieldLaw) : Kernel Line ℝ :=
  (Kernel.id ×ₖ Kernel.const Line (ν : Measure Passage)).map (terminal τ)

instance (τ : Time) (ν : FieldLaw) : IsMarkovKernel (transition τ ν) := by
  unfold transition
  exact Kernel.IsMarkovKernel.map _ (measurable_terminal τ)

theorem transition_eq (τ : Time) (ν : FieldLaw) (f : Line) :
    transition τ ν f = (ν : Measure Passage).map (output τ f) := by
  rw [transition,Kernel.map_apply _ (measurable_terminal τ),Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map (measurable_terminal τ) (by fun_prop)]
  rfl

theorem joint_eq (τ : Time) (σ : LineLaw) (ν : FieldLaw) :
    (σ.prod ν : Measure Pair).map (joint τ) = (σ : Measure Line) ⊗ₘ transition τ ν := by
  ext S hS
  rw [ProbabilityMeasure.toMeasure_prod,Measure.map_apply (measurable_joint τ) hS,
    Measure.prod_apply ((measurable_joint τ) hS),Measure.compProd_apply hS]
  refine lintegral_congr fun f => ?_
  rw [transition_eq,Measure.map_apply (measurable_output τ f)
    ((show Measurable (Prod.mk f : ℝ → Line × ℝ) from by fun_prop) hS)]
  rfl

def Agreement (σ : LineLaw) (P Q : FieldLaw) (τ : Time) :=
  IdentDistrib (joint τ) (joint τ) (σ.prod P : Measure Pair) (σ.prod Q : Measure Pair)

theorem Agreement.conditional (h : Agreement σ P Q τ) :
    ∀ᵐ f ∂(σ : Measure Line),
      IdentDistrib (output τ f) (output τ f) (P : Measure Passage) (Q : Measure Passage) := by
  have he := h.map_eq
  rw [joint_eq,joint_eq] at he
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with f hf
  rw [transition_eq,transition_eq] at hf
  exact ⟨(measurable_output _ _).aemeasurable,(measurable_output _ _).aemeasurable,hf⟩

end
end KPZ.Flat
