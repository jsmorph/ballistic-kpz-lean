module

public import KPZ.Flat.Composition

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B}

theorem via {X : A → B} (h : MeasurePreserving X μ ν) {f : B → C} (hf : Measurable f) :
    IdentDistrib (f ∘ X) f μ ν := by
  refine ⟨(hf.comp h.measurable).aemeasurable,hf.aemeasurable,?_⟩
  rw [← Measure.map_map hf h.measurable,h.map_eq]

theorem with_extra [SFinite μ] [SFinite ν] (η : Measure D) [SFinite η]
    {f : A → C} {g : B → C} (hf : Measurable f) (hg : Measurable g)
    (h : IdentDistrib f g μ ν) :
    IdentDistrib (Prod.map f (id : D → D)) (Prod.map g id) (μ.prod η) (ν.prod η) := by
  refine ⟨(hf.prodMap measurable_id).aemeasurable,(hg.prodMap measurable_id).aemeasurable,?_⟩
  rw [← Measure.map_prod_map _ _ hf measurable_id,← Measure.map_prod_map _ _ hg measurable_id,
    h.map_eq]

theorem flip_last (μ : Measure A) (ν : Measure B) (η : Measure C)
    [SFinite μ] [SFinite ν] [SFinite η] :
    MeasurePreserving (fun w : (A × B) × C => ((w.1.1,w.2),w.1.2))
      ((μ.prod ν).prod η) ((μ.prod η).prod ν) := by
  have hs : MeasurePreserving Prod.swap (ν.prod η) (η.prod ν) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact ((measurePreserving_prodAssoc μ η ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ ν η))

theorem group_last (μ : Measure A) (ν : Measure B) (η : Measure C)
    [SFinite μ] [SFinite ν] [SFinite η] :
    MeasurePreserving (fun w : A × B × C => ((w.1,w.2.2),w.2.1))
      (μ.prod (ν.prod η)) ((μ.prod η).prod ν) :=
  (flip_last μ ν η).comp ((measurePreserving_prodAssoc μ ν η).symm MeasurableEquiv.prodAssoc)

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time}

def sign (w : Pair) : Pair := (-w.1,w.2)

theorem sign_law (h : Brownian.Law σ 2) (P : FieldLaw) :
    MeasurePreserving sign (σ.prod P : Measure Pair) (σ.prod P) :=
  (neg_law h).prod (MeasurePreserving.id _)

def back (τ : Time) (w : Pair) := -Profiles.evolve τ (sign w)

@[fun_prop] theorem measurable_sign : Measurable sign := measurable_fst.neg.prodMk measurable_snd

@[fun_prop] theorem measurable_back (τ : Time) : Measurable (back τ) :=
  ((measurable_evolve τ).comp measurable_sign).neg

def against (τ : Time) (w : Pair) : Images := (back τ w,w.1)

@[fun_prop] theorem measurable_against (τ : Time) : Measurable (against τ) :=
  (measurable_back τ).prodMk measurable_fst

def pin (w : Images) : Images :=
  (w.1 - ContinuousMap.const ℝ (w.1 0),w.2 - ContinuousMap.const ℝ (w.1 0))

@[fun_prop] theorem measurable_pin : Measurable pin := by
  have hc : Continuous pin := by unfold pin; fun_prop
  exact hc.measurable

def Adjoint (σ : LineLaw) (Q : FieldLaw) :=
  ∀ τ, IdentDistrib (along τ) (pin ∘ against τ) (σ.prod Q : Measure Pair) (σ.prod Q)

end
end KPZ.Flat
