module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
  {f t : (ι → ℝ) → ι → ℝ}

def adjust (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι) := if P i then x i + f x i else x i

def flip (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι) := if P i then f x i - x i else x i

theorem preserve (hf : Measurable f)
    (hd : ∀ x y, (∀ i, ¬ P i → x i = y i) → ∀ i, P i → f x i = f y i)
    {g : (Subtype P → ℝ) → (Subtype P → ℝ) → Subtype P → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hg' : ∀ a, MeasurePreserving (g a) volume volume)
    (ht : ∀ x i, ¬ P i → t x i = x i)
    (hu : ∀ x, (fun i : Subtype P => t x i.val) =
      g (fun i => f x i.val) (fun i => x i.val)) :
    MeasurePreserving t volume volume := by
  let A := {i // ¬P i} → ℝ
  let B := Subtype P → ℝ
  let e : (ι → ℝ) ≃ᵐ A × B :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) P).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e volume volume :=
    Measure.measurePreserving_swap.comp (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) P)
  let F (a : A) := (e (f (e.symm (a,0)))).2
  have hm : Measurable F :=
    (e.measurable.comp (hf.comp (e.symm.measurable.comp
      (measurable_id.prodMk measurable_const)))).snd
  let H (q : A × B) := (q.1,g (F q.1) q.2)
  have hp : MeasurePreserving H volume volume :=
    (MeasurePreserving.id volume).skew_product (g := fun a => g (F a))
      (hg.comp ((hm.comp measurable_fst).prodMk measurable_snd))
      (Eventually.of_forall fun _ => (hg' _).map_eq)
  have hv : t = e.symm ∘ H ∘ e := by
    funext x
    apply e.injective
    simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
    apply Prod.ext
    · exact funext fun i => ht x i.val i.property
    have hh : (e (e.symm ((e x).1,0))).1 = (e x).1 := by simp
    have hi : (e (f x)).2 = F (e x).1 := funext fun i =>
      hd _ _ (fun j hj => congrFun hh.symm ⟨j,hj⟩) i.val i.property
    exact (hu x).trans (congrArg (fun a => g a (e x).2) hi)
  rw [hv]
  exact (he.symm e).comp (hp.comp he)

theorem adjust_preserving (hf : Measurable f)
    (hd : ∀ x y, (∀ i, ¬ P i → x i = y i) → ∀ i, P i → f x i = f y i) :
    MeasurePreserving (adjust P f) volume volume := by
  apply preserve P hf hd (g := fun a b => b+a)
    (measurable_snd.add measurable_fst) (measurePreserving_add_right _)
  · exact fun _ _ hi => ite_eq_right hi
  exact fun _ => funext fun i => ite_eq_left i.property

theorem flip_preserving (hf : Measurable f)
    (hd : ∀ x y, (∀ i, ¬ P i → x i = y i) → ∀ i, P i → f x i = f y i) :
    MeasurePreserving (flip P f) volume volume := by
  apply preserve P hf hd (g := fun a b => a-b)
    (measurable_fst.sub measurable_snd) (Measure.measurePreserving_sub_left _)
  · exact fun _ _ hi => ite_eq_right hi
  exact fun _ => funext fun i => ite_eq_left i.property

end
end KPZ.Triangle
