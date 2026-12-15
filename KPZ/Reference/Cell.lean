module

public import Martin2004.Probability.BurkeCell
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

abbrev Rate := Set.Ioo (0:ℝ) 1

def leftLaw (a : Rate) := expMeasure (1-a.val)
def rightLaw (a : Rate) := expMeasure a.val

instance (a : Rate) : IsProbabilityMeasure (leftLaw a) :=
  isProbabilityMeasure_expMeasure (sub_pos.mpr a.property.2)

instance (a : Rate) : IsProbabilityMeasure (rightLaw a) :=
  isProbabilityMeasure_expMeasure a.property.1

def pairLaw (a : Rate) := (leftLaw a).prod (rightLaw a)

instance (a : Rate) : IsProbabilityMeasure (pairLaw a) := by unfold pairLaw; infer_instance

def difference (x : ℝ × ℝ) := x.1 - x.2

@[fun_prop] theorem measurable_difference : Measurable difference := measurable_fst.sub measurable_snd

def stepLaw (a : Rate) := (pairLaw a).map difference

instance (a : Rate) : IsProbabilityMeasure (stepLaw a) :=
  (Measure.isProbabilityMeasure_map_iff measurable_difference.aemeasurable).mpr inferInstance

def split (x : ℝ × ℝ) : ℝ × ℝ := (x.2 + max x.1 0,x.2 + max (-x.1) 0)

def combine (x : ℝ × ℝ) : ℝ × ℝ := (difference x,min x.1 x.2)

@[fun_prop] theorem measurable_split : Measurable split := by unfold split; fun_prop
@[fun_prop] theorem measurable_combine : Measurable combine := by unfold combine; fun_prop

@[simp] theorem split_combine (x : ℝ × ℝ) : split (combine x) = x := by
  rcases x with ⟨x,y⟩
  simp only [split,combine,difference,Prod.mk.injEq]
  constructor <;> grind

@[simp] theorem combine_split (x : ℝ × ℝ) : combine (split x) = x := by
  rcases x with ⟨x,y⟩
  simp only [split,combine,difference,Prod.mk.injEq]
  constructor <;> grind

theorem split_law (a : Rate) :
    MeasurePreserving split ((stepLaw a).prod (expMeasure 1)) (pairLaw a) := by
  have hm : MeasurePreserving (fun z : ℝ × ℝ × ℝ => ((burkeMap z).1,(burkeMap z).2.1))
      (burkeLaw a.val) (pairLaw a) :=
    ⟨by unfold burkeMap; fun_prop,map_burkePair_burkeLaw a.property.1 a.property.2⟩
  have ha := measurePreserving_prodAssoc (leftLaw a) (rightLaw a) (expMeasure 1)
  have hd : MeasurePreserving difference (pairLaw a) (stepLaw a) := ⟨measurable_difference,rfl⟩
  have hi := hd.prod (MeasurePreserving.id (expMeasure 1))
  refine ⟨measurable_split,?_⟩
  rw [← hi.map_eq,Measure.map_map measurable_split hi.measurable]
  convert (hm.comp ha).map_eq using 2
  · funext z
    change (z.2 + max (z.1.1-z.1.2) 0,z.2 + max (-(z.1.1-z.1.2)) 0) =
      (z.2 + max (z.1.1-z.1.2) 0,z.2 + max (z.1.2-z.1.1) 0)
    rw [neg_sub]
  rfl

theorem combine_law (a : Rate) :
    MeasurePreserving combine (pairLaw a) ((stepLaw a).prod (expMeasure 1)) := by
  refine ⟨measurable_combine,?_⟩
  rw [← (split_law a).map_eq,Measure.map_map measurable_combine measurable_split,
    show combine ∘ split = id from funext combine_split,Measure.map_id]

end
end KPZ.Reference
