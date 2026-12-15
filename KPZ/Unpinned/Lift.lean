module

public import KPZ.Flat.Products

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Flat

def add (z : Line × ℝ) := z.1 + ContinuousMap.const ℝ z.2

@[simp] theorem add_eval (z : Line × ℝ) (x : ℝ) : add z x = z.1 x + z.2 := rfl

@[fun_prop] theorem measurable_add : Measurable add := by
  have h : Continuous add := by unfold add; fun_prop
  exact h.measurable

def law (σ : LineLaw) : Measure Line := ((σ : Measure Line).prod volume).map add

theorem add_law (σ : LineLaw) :
    MeasurePreserving add ((σ : Measure Line).prod volume) (law σ) :=
  ⟨measurable_add,rfl⟩

theorem evaluation (σ : LineLaw) (x : ℝ) :
    MeasurePreserving (fun f : Line => f x) (law σ) volume := by
  have h := (MeasurePreserving.id (σ : Measure Line)).skew_product
    (g := fun f t => t + f x)
    (measurable_snd.add ((ContinuousMap.measurable_eval x).comp measurable_fst))
    (ae_of_all _ fun f => (measurePreserving_add_right volume (f x)).map_eq)
  refine ⟨ContinuousMap.measurable_eval _,?_⟩
  rw [law,Measure.map_map (ContinuousMap.measurable_eval _) measurable_add]
  refine (Measure.map_congr ?_).trans (measurePreserving_snd.comp h).map_eq
  exact ae_of_all _ fun z => add_comm (z.1 x) z.2

instance (σ : LineLaw) : SigmaFinite (law σ) := by
  apply SigmaFinite.of_map _ (evaluation σ 0).measurable.aemeasurable
  rw [(evaluation σ 0).map_eq]
  infer_instance

def sample (u : Pair × ℝ) : Pair := (add (u.1.1,u.2),u.1.2)

theorem sample_law (σ : LineLaw) (ν : FieldLaw) :
    MeasurePreserving sample ((σ.prod ν : Measure Pair).prod volume)
      ((law σ).prod (ν : Measure Passage)) :=
  ((add_law σ).prod (MeasurePreserving.id _)).comp (flip_last
    (σ : Measure Line) (ν : Measure Passage) (volume : Measure ℝ))

def lift (z : Images × ℝ) : Images := (add (z.1.1,z.2),add (z.1.2,z.2))

@[fun_prop] theorem measurable_lift : Measurable lift := by
  unfold lift
  fun_prop

theorem lift_adjoint (ha : Adjoint σ ν) (τ : Time) :
    let μ := (σ.prod ν : Measure Pair).prod (volume : Measure ℝ)
    IdentDistrib (lift ∘ Prod.map (along τ) id) (lift ∘ Prod.map (against τ) id) μ μ := by
  intro μ
  have he := (with_extra volume (measurable_along τ)
    (measurable_pin.comp (measurable_against τ)) (ha τ)).comp measurable_lift
  have hm : MeasurePreserving (fun z : Pair × ℝ => (z.1,z.2-back τ z.1 0)) μ μ :=
    (MeasurePreserving.id _).skew_product (g := fun w t => t-back τ w 0)
      (measurable_snd.sub (((ContinuousMap.measurable_eval 0).comp
        (measurable_back τ)).comp measurable_fst))
      (ae_of_all _ fun _ => (measurePreserving_sub_right volume _).map_eq)
  have hv := via hm (measurable_lift.comp ((measurable_against τ).prodMap measurable_id))
  refine he.trans ((IdentDistrib.of_ae_eq he.aemeasurable_snd ?_).trans hv)
  filter_upwards with z
  ext x <;> simp [lift,pin,against] <;> ring

end
end KPZ.Unpinned
