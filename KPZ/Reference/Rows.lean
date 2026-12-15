module

public import KPZ.Reference.Cell

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

abbrev Row := ℤ → ℝ
abbrev Rows := Row × Row

def iid {E : Type*} [MeasurableSpace E] (μ : Measure E) : Measure (ℤ → E) :=
  Measure.infinitePi fun _ => μ

instance {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iid μ) := by unfold iid; infer_instance

def rearrange := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ℤ

theorem pairing (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving rearrange.symm ((iid μ).prod (iid ν)) (iid (μ.prod ν)) := by
  refine ⟨rearrange.symm.measurable,?_⟩
  refine ((Measure.isProjectiveLimit_infinitePi _).unique ?_).symm
  intro I
  rw [Measure.map_map (Finset.measurable_restrict _) rearrange.symm.measurable]
  have h₁ : MeasurePreserving I.restrict (iid μ) (Measure.pi fun _ => μ) :=
    ⟨I.measurable_restrict,Measure.infinitePi_map_restrict _⟩
  have h₂ : MeasurePreserving I.restrict (iid ν) (Measure.pi fun _ => ν) :=
    ⟨I.measurable_restrict,Measure.infinitePi_map_restrict _⟩
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => μ) (fun _ => ν)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ I)
  exact (he.comp (h₁.prod h₂)).map_eq

def applyRows (f : ℝ × ℝ → ℝ × ℝ) (w : Rows) : Rows :=
  (fun i => (f (w.1 i,w.2 i)).1,fun i => (f (w.1 i,w.2 i)).2)

theorem row_map {μ ν μ' θ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure θ] {f : ℝ × ℝ → ℝ × ℝ}
    (hf : MeasurePreserving f (μ.prod ν) (μ'.prod θ)) :
    MeasurePreserving (applyRows f) ((iid μ).prod (iid ν)) ((iid μ').prod (iid θ)) := by
  have he : MeasurePreserving (fun x : ℤ → ℝ × ℝ => fun i => f (x i))
      (iid (μ.prod ν)) (iid (μ'.prod θ)) := by
    refine ⟨Measurable.of_eval fun i => hf.measurable.comp (measurable_pi_apply i),?_⟩
    have hm := Measure.infinitePi_map_pi (fun _ : ℤ => μ.prod ν)
      (f := fun _ => f) (fun _ => hf.measurable)
    simp only [hf.map_eq] at hm
    exact hm
  exact ((pairing μ' θ).symm rearrange.symm).comp (he.comp (pairing μ ν))

def move (k : ℤ) (x : Row) : Row := fun i => x (i+k)

theorem move_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℤ) :
    MeasurePreserving (move k) (iid μ) (iid μ) :=
  ⟨by unfold move; fun_prop,Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => μ) (Equiv.addRight k).injective⟩

def regroup (w : Rows) : Rows := (w.1,move (-1) w.2)

def swapLayer : Rows → Rows := applyRows combine ∘ regroup ∘ applyRows split

def law (a : Rate) : Measure Rows := (iid (stepLaw a)).prod (iid (expMeasure 1))

instance (a : Rate) : IsProbabilityMeasure (law a) := by unfold law; infer_instance

theorem swap_law (a : Rate) : MeasurePreserving swapLayer (law a) (law a) := by
  have hh := (MeasurePreserving.id (iid (leftLaw a))).prod (move_law (rightLaw a) (-1))
  exact (row_map (combine_law a)).comp (hh.comp (row_map (split_law a)))

end
end KPZ.Reference
