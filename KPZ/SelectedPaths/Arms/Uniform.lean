module

public import KPZ.SelectedPaths.Arms.Costs
public import Mathlib.Probability.UniformOn

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

open ProbabilityTheory

variable {g : Grid} {c : Setup}

def single (g : Grid) : Measure (Fin g.rows) := uniformOn Set.univ

instance (g : Grid) : IsProbabilityMeasure (single g) := by
  let : Nonempty (Fin g.rows) := ⟨start g⟩
  unfold single
  infer_instance

def phases (g : Grid) := Measure.infinitePi fun _ : ℤ => single g

instance (g : Grid) : IsProbabilityMeasure (phases g) := by unfold phases; infer_instance

def law (g : Grid) (Λ : ℕ) : Measure (Sample g) := (phases g).prod (inputs Λ)

instance (g : Grid) (Λ : ℕ) : IsProbabilityMeasure (law g Λ) := by unfold law; infer_instance

theorem independent_phases (g : Grid) :
    iIndepFun (fun i : ℤ => fun θ : ℤ → Fin g.rows => θ i) (phases g) :=
  iIndepFun_infinitePi (P := fun _ : ℤ => single g) (X := fun _ x => x) (fun _ => measurable_id)

theorem relative_law (g : Grid) (k : ℤ) : MeasurePreserving (relative g k) (single g) (single g) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun a => ?_⟩
  have he : relative g k ⁻¹' {a} = {relative g k a} := by
    ext b
    change relative g k b = a ↔ b = relative g k a
    exact (relative_twice g k).eq_iff
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he,single,
    uniformOn_univ,uniformOn_univ,Measure.count_singleton,Measure.count_singleton]

def pairLaw (g : Grid) : Measure (Phases g) := (single g).prod (single g)

instance (g : Grid) : IsProbabilityMeasure (pairLaw g) := by unfold pairLaw; infer_instance

theorem pair_mass (g : Grid) (p : Phases g) :
    (pairLaw g).real {p} = 1/(Fintype.card (Phases g):ℝ) := by
  rcases p with ⟨a,b⟩
  rw [Measure.real,pairLaw,← Set.singleton_prod_singleton,Measure.prod_prod,single,
    uniformOn_univ,uniformOn_univ,Measure.count_singleton,Measure.count_singleton]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    Phases,Fintype.card_prod,Nat.cast_mul,one_div,mul_inv]

theorem offsets_law (g : Grid) (i k : ℤ) : MeasurePreserving (offsets g i k) (phases g) (pairLaw g) := by
  have hm (i : ℤ) : MeasurePreserving (fun θ : ℤ → Fin g.rows => relative g k (θ i))
      (phases g) (single g) :=
    (relative_law g k).comp (measurePreserving_eval_infinitePi (fun _ : ℤ => single g) i)
  have hi := (independent_phases g).comp (fun _ => relative g k) (fun _ => measurable_of_countable _)
  have h := (hi.indepFun (show i ≠ i+1 by omega)).map_prod_eq_prod_map_map
    (hm i).measurable.aemeasurable (hm (i+1)).measurable.aemeasurable
  exact ⟨(hm i).measurable.prodMk (hm (i+1)).measurable,
    h.trans (congrArg₂ Measure.prod (hm i).map_eq (hm (i+1)).map_eq)⟩

end
end KPZ.SelectedPaths.Arms
