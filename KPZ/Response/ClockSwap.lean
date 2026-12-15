module

public import KPZ.Response.ReadClocks
public import KPZ.IndependentProducts

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open scoped Classical

def fill (S : Set Tile) (y w : Input) : Input :=
  fun i => if i ∈ S then w i else y i

def swap (S : Set Tile) (p : Input × Input) : Input × Input :=
  (fill S p.1 p.2,fill S p.2 p.1)

variable {S T : Set Tile} {y w : Input}

@[simp] theorem fill_inside {i : Tile} (hi : i ∈ S) (y w : Input) : fill S y w i = w i :=
  ite_eq_left hi

@[simp] theorem fill_outside {i : Tile} (hi : i ∉ S) (y w : Input) : fill S y w i = y i :=
  ite_eq_right hi

theorem fill_eqOn (S : Set Tile) (y w : Input) : Set.EqOn (fill S y w) w S :=
  fun _ hi => fill_inside hi _ _

theorem fill_eqOn_compl (S : Set Tile) (y w : Input) :
    Set.EqOn (fill S y w) y Sᶜ :=
  fun _ hi => fill_outside hi _ _

@[fun_prop] theorem fill_measurable {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Input}
    (S : Set Tile) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => fill S (f x) (g x)) := by
  refine Measurable.of_eval fun _ => ?_
  exact Measurable.ite (MeasurableSet.const _) ((measurable_pi_apply _).comp hg)
    ((measurable_pi_apply _).comp hf)

@[fun_prop] theorem swap_measurable (S : Set Tile) : Measurable (swap S) :=
  (fill_measurable _ measurable_fst measurable_snd).prodMk
    (fill_measurable _ measurable_snd measurable_fst)

theorem swap_involutive (S : Set Tile) : Function.Involutive (swap S) := by
  intro p
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [swap,fill,hi]

theorem swap_commute (S T : Set Tile) : Function.Commute (swap S) (swap T) := by
  intro p
  apply Prod.ext <;> funext i <;> by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [swap,fill,hs,ht]

def sectionLaw (S : Set Tile) : Measure (S → Counts) := law.map (fun y => S.domRestrict y)

instance (S : Set Tile) : IsProbabilityMeasure (sectionLaw S) :=
  (Measure.isProbabilityMeasure_map_iff S.measurable_restrict.aemeasurable).mpr inferInstance

def divide (S : Set Tile) : Input ≃ᵐ (S → Counts) × (↥Sᶜ → Counts) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Counts) (· ∈ S)

theorem divide_law (S : Set Tile) :
    MeasurePreserving (divide S) law ((sectionLaw S).prod (sectionLaw Sᶜ)) := by
  have hi : iIndepFun (fun i (y : Input) => y i) law :=
    iIndepFun_infinitePi (P := fun _ => unitLaw) (X := fun _ y => y) (fun _ => measurable_id)
  have he := hi.indepFun_set S Sᶜ disjoint_compl_right (fun i => measurable_pi_apply i)
  exact ⟨(divide S).measurable,he.map_prod_eq_prod_map_map
    S.measurable_restrict.aemeasurable Sᶜ.measurable_restrict.aemeasurable⟩

theorem divide_fill (S : Set Tile) (y w : Input) :
    divide S (fill S y w) = ((divide S w).1,(divide S y).2) := by
  exact Prod.ext (funext fun i => fill_inside i.property y w)
    (funext fun i => fill_outside i.property y w)

theorem swap_law (S : Set Tile) :
    MeasurePreserving (swap S) (law.prod law) (law.prod law) := by
  let μ := sectionLaw S
  let ν := sectionLaw Sᶜ
  have h := divide_law S
  have g := h.symm (divide S)
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have he := (g.prod g).comp ((exchange_products μ μ ν ν).comp
    ((hs.prod (MeasurePreserving.id (ν.prod ν))).comp
      ((exchange_products μ ν μ ν).comp (h.prod h))))
  convert he using 1
  ext1 p
  apply Prod.ext
  · exact (divide S).eq_symm_apply.mpr (divide_fill _ _ _)
  · exact (divide S).eq_symm_apply.mpr (divide_fill _ _ _)

abbrev Pair := Input × Input

def refill (S : Set Tile) (p q : Pair) : Pair :=
  (fill S p.1 q.1,fill S p.2 q.2)

@[fun_prop] theorem measurable_refill (S : Set Tile) : Measurable (Function.uncurry (refill S)) :=
  (fill_measurable S measurable_fst.fst measurable_snd.fst).prodMk
    (fill_measurable S measurable_fst.snd measurable_snd.snd)

theorem refill_law (S : Set Tile) :
    MeasurePreserving (Function.uncurry (refill S)) ((law.prod law).prod (law.prod law))
      (law.prod law) := by
  have hf : MeasurePreserving (Function.uncurry (fill S)) (law.prod law) law :=
    measurePreserving_fst.comp (swap_law S)
  exact (hf.prod hf).comp (exchange_products law law law law)

theorem refill_swap (S T : Set Tile) (p q : Pair) :
    refill S (swap T p) (swap T q) = swap T (refill S p q) := by
  apply Prod.ext <;> funext i <;> by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [swap,fill,refill,hs,ht]

theorem refill_inside (h : T ⊆ S) (p q : Pair) :
    refill S (swap T p) q = refill S p q := by
  apply Prod.ext <;> funext i <;> by_cases ht : i ∈ T
  all_goals first | simp only [refill,swap,fill_inside (h ht)]
                  | simp [refill,swap,fill,ht]

end Coordinates

end Response

end
end KPZ
