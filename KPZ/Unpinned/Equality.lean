module

public import KPZ.Unpinned.Operator
public import KPZ.Transition.Endpoints
public import KPZ.Jump.Theorem

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Flat
open scoped InnerProductSpace

variable {P Q : FieldLaw}

theorem forward_preserves (h : Normalized σ ν) (τ : Time) :
    MeasurePreserving (Profiles.evolve τ) ((law σ).prod (ν : Measure Passage)) (law σ) := by
  let μ := (σ.prod ν : Measure Pair).prod (volume : Measure ℝ)
  have ht : MeasurePreserving (fun z : Pair × ℝ => (z.1,z.2 + Profiles.evolve τ z.1 0)) μ μ :=
    (MeasurePreserving.id _).skew_product (g := fun w r => r + Profiles.evolve τ w 0)
      (measurable_snd.add (((ContinuousMap.measurable_eval 0).comp
        (measurable_evolve τ)).comp measurable_fst))
      (ae_of_all _ fun _ => (measurePreserving_add_right volume _).map_eq)
  have he := (add_law σ).comp (((update_law h τ).prod (MeasurePreserving.id volume)).comp ht)
  refine ⟨measurable_evolve _,?_⟩
  rw [← (sample_law σ ν).map_eq,Measure.map_map (measurable_evolve _) (sample_law σ ν).measurable]
  refine (Measure.map_congr ?_).trans he.map_eq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Jump.stable_ae h τ)] with z hz
  change Profiles.evolve τ (offset z.2 z.1) =
    add (update τ z.1,z.2+Profiles.evolve τ z.1 0)
  rw [shifted hz]
  ext x
  simp

def transition (h : Normalized σ ν) (τ : Time) := step (forward_preserves h τ)

theorem transition_apply (h : Normalized σ ν) (τ : Time) (b : Space σ) :
    transition h τ b =ᵐ[law σ] (fun f => ∫ F, b (Profiles.evolve τ (f,F)) ∂(ν : Measure Passage)) :=
  step_apply _ _

private theorem translated (h : Normalized σ ν) (τ : Time) :
    IdentDistrib (along τ) (lift ∘ Prod.map (along τ) id)
      ((law σ).prod (ν : Measure Passage)) ((σ.prod ν : Measure Pair).prod volume) := by
  have hf := via (sample_law σ ν) (measurable_along τ)
  refine hf.symm.trans (IdentDistrib.of_ae_eq hf.aemeasurable_fst ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Jump.stable_ae h τ)] with z hz
  exact Prod.ext rfl (shifted hz z.2)

theorem full_agreement (hp : Normalized σ P) (hq : Normalized σ Q)
    (he : Transition.Agreement σ P Q τ) :
    IdentDistrib (along τ) (along τ)
      ((law σ).prod (P : Measure Passage)) ((law σ).prod (Q : Measure Passage)) :=
  (translated hp τ).trans (((with_extra volume (measurable_along τ) (measurable_along τ)
    he).comp measurable_lift).trans (translated hq τ).symm)

theorem equality (hp : Normalized σ P) (hq : Normalized σ Q)
    (he : Transition.Agreement σ P Q τ) :
    transition hp τ = transition hq τ := by
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℝ
  intro a
  rw [transition,transition,step_inner,step_inner]
  exact ((full_agreement hp hq he).comp (((Lp.stronglyMeasurable a).measurable.comp
    measurable_fst).mul ((Lp.stronglyMeasurable b).measurable.comp measurable_snd))).integral_eq

theorem proposition_36_1 (hp : Normalized σ P) (hq : Normalized σ Q)
    (hg : Growth σ) (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q)
    (ha : Adjoint σ Q) (τ : Time) :
    transition hp τ = transition hq τ :=
  equality hp hq (Transition.agreement hp hq hg ha (Jump.averaged_many hp hq hs hs' ha) τ)

end
end KPZ.Unpinned
