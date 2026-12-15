module

public import KPZ.Transition.Agreement
public import KPZ.Flat.Determine
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set
noncomputable section

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time}

open scoped ProbabilityTheory

def output (τ : Time) (f : Line) (F : Passage) := Profiles.evolve τ (f,F)

@[fun_prop] theorem measurable_output (τ : Time) (f : Line) : Measurable (output τ f) :=
  (measurable_evolve τ).comp (measurable_const.prodMk measurable_id)

def transition (τ : Time) (P : FieldLaw) : Kernel Line Line :=
  (Kernel.id ×ₖ Kernel.const Line (P : Measure Passage)).map (Profiles.evolve τ)

instance (τ : Time) (P : FieldLaw) : IsMarkovKernel (transition τ P) :=
  Kernel.IsMarkovKernel.map _ (measurable_evolve τ)

theorem transition_eq (τ : Time) (P : FieldLaw) (f : Line) :
    transition τ P f = (P : Measure Passage).map (output τ f) := by
  rw [transition,Kernel.map_apply _ (measurable_evolve τ),Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map (measurable_evolve τ) (by fun_prop)]
  rfl

theorem along_eq (τ : Time) (σ : LineLaw) (P : FieldLaw) :
    (σ.prod P : Measure Pair).map (Flat.along τ) = (σ : Measure Line) ⊗ₘ transition τ P := by
  ext S hS
  rw [ProbabilityMeasure.toMeasure_prod,Measure.map_apply (Flat.measurable_along τ) hS,
    Measure.prod_apply ((Flat.measurable_along τ) hS),Measure.compProd_apply hS]
  refine lintegral_congr fun f => ?_
  rw [transition_eq,Measure.map_apply (measurable_output τ f)
    ((show Measurable (Prod.mk f : Line → Line × Line) from by fun_prop) hS)]
  rfl

theorem Agreement.conditional (h : Agreement σ P Q τ) :
    ∀ᵐ f ∂(σ : Measure Line),
      IdentDistrib (output τ f) (output τ f) (P : Measure Passage) (Q : Measure Passage) := by
  have he := h.map_eq
  rw [along_eq,along_eq] at he
  filter_upwards [Kernel.ae_eq_of_compProd_eq he] with f hf
  rw [transition_eq,transition_eq] at hf
  exact ⟨(measurable_output _ _).aemeasurable,(measurable_output _ _).aemeasurable,hf⟩

theorem limit_law {f : ℕ → Line} {c : ℕ → ℝ} {U : Passage → Line}
    (hf : ∀ n, IdentDistrib (output τ (f n)) (output τ (f n))
      (P : Measure Passage) (Q : Measure Passage))
    (hu : Measurable U)
    (hp : ∀ᵐ F ∂(P : Measure Passage), ∀ y : ℝ,
      Tendsto (fun n => output τ (f n) F y - c n) atTop (𝓝 (U F y)))
    (hq : ∀ᵐ F ∂(Q : Measure Passage), ∀ y : ℝ,
      Tendsto (fun n => output τ (f n) F y - c n) atTop (𝓝 (U F y))) :
    IdentDistrib U U (P : Measure Passage) (Q : Measure Passage) := by
  let V (n : ℕ) (g : Line) (q : ℚ) := g q - c n
  have hv (n : ℕ) : Measurable (V n) :=
    Measurable.of_eval fun q => (ContinuousMap.measurable_eval _).sub_const _
  have ht {R : FieldLaw} (hr : ∀ᵐ F ∂(R : Measure Passage), ∀ y : ℝ,
      Tendsto (fun n => output τ (f n) F y - c n) atTop (𝓝 (U F y))) :
      TendstoInDistribution (fun n => V n ∘ output τ (f n)) atTop (Flat.readLine ∘ U)
        (fun _ => (R : Measure Passage)) R := by
    refine tendstoInDistribution_of_ae_tendsto
      (fun n => ((hv n).comp (measurable_output _ _)).aemeasurable)
      (Flat.readLine_embedding.measurable.comp hu).aemeasurable ?_
    filter_upwards [hr] with F hF
    exact tendsto_pi_nhds.mpr fun q => hF q
  have he := tendsto_nhds_unique_of_eventuallyEq (ht hp).tendsto (ht hq).tendsto
    (Eventually.of_forall fun n => Subtype.ext ((hf n).comp (hv n)).map_eq)
  refine ⟨hu.aemeasurable,hu.aemeasurable,Flat.readLine_embedding.map_injective ?_⟩
  rw [Measure.map_map Flat.readLine_embedding.measurable hu,
    Measure.map_map Flat.readLine_embedding.measurable hu]
  exact congrArg ProbabilityMeasure.toMeasure he

end

end KPZ.Transition
