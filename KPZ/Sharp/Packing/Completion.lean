module

public import KPZ.Sharp.Packing.Seeds
public import KPZ.Local.Exterior

@[expose] public section

namespace KPZ.Sharp.Packing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local ProbabilityTheory
open scoped Classical

def mix (S : Set Point) (q : Environment × Inputs) : Inputs :=
  (fun t x => if (t,x) ∈ S then q.1 t x else q.2.1 t x,q.2.2)

theorem mix_measurable (S : Set Point) : Measurable (mix S) := by
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun x => ?_)
    (by fun_prop)
  split <;> fun_prop

theorem mix_law (Λ : ℕ) (S : Set Point) :
    MeasurePreserving (mix S) ((world Λ).prod (inputs Λ)) (inputs Λ) := by
  have hs : MeasurePreserving Prod.swap ((inputs Λ).prod (inputs Λ))
      ((inputs Λ).prod (inputs Λ)) := ⟨measurable_swap,Measure.prod_swap⟩
  have hp := ((Road.bits_law Λ).prod (MeasurePreserving.id (inputs Λ))).comp hs
  have he : mix S ∘ (Prod.map Prod.fst id ∘ Prod.swap) = Function.uncurry (replaceBits Sᶜ) := by
    funext p
    simp [Function.uncurry,mix,replaceBits]
  have hm := congrArg (fun f => ((inputs Λ).prod (inputs Λ)).map f) he
  rw [(replaceBits_law Λ _).map_eq,← Measure.map_map (mix_measurable _) hp.measurable,
    hp.map_eq] at hm
  exact ⟨mix_measurable _,hm⟩

def complete (Λ : ℕ) (s : Bool) (S : Set Point) (ω : Inputs) :=
  mix S (ω.1,fresh Λ s ω.2)

theorem complete_law (Λ : ℕ) (s : Bool) (S : Set Point) :
    MeasurePreserving (complete Λ s S) (inputs Λ) (inputs Λ) :=
  (mix_law Λ S).comp ((MeasurePreserving.id _).prod (fresh_law Λ s))

def select (S : Set Point) (z : Environment) := fun p : S => z p.val.1 p.val.2

def paste (S : Set Point) (q : (S → Bool) × Inputs) : Inputs :=
  (fun t x => if h : (t,x) ∈ S then q.1 ⟨(t,x),h⟩ else q.2.1 t x,q.2.2)

theorem paste_measurable (S : Set Point) : Measurable (paste S) := by
  refine Measurable.prodMk (Measurable.of_eval fun t => Measurable.of_eval fun x => ?_)
    (by fun_prop)
  split <;> fun_prop

theorem complete_eq (Λ : ℕ) (s : Bool) (S : Set Point) :
    complete Λ s S = paste S ∘ Prod.map (select S) (fresh Λ s) := by
  funext ω
  simp [complete,paste,mix,select]

variable {S T : Set Point} {p : Point} {ω η : Inputs}

theorem complete_independent (Λ : ℕ) (h : Disjoint S T) :
    IndepFun (complete Λ false S) (complete Λ true T) (inputs Λ) := by
  have hi : IndepFun (select S) (select T) (world Λ) :=
    (world_independent Λ).indepFun_set S T h (fun _ => by fun_prop)
  have hm (S) : Measurable (select S) := by unfold select; fun_prop
  have hh := independent_products hi (fresh_independent Λ) (hm S) (hm T)
    (fresh_law _ _).measurable (fresh_law _ _).measurable
  rw [complete_eq,complete_eq]
  exact hh.comp (paste_measurable S) (paste_measurable T)

theorem complete_agree (Λ : ℕ) (s : Bool) (S : Set Point) (h : Agree ω η p) :
    Agree (complete Λ s S ω) (complete Λ s S η) p := by
  constructor
  · simp only [complete,mix,fresh,Function.comp_apply,split,toss,stream,h.1,h.2]
  funext n
  simp only [complete,mix,fresh,Function.comp_apply,split,stream,h.2]

theorem complete_bit (Λ : ℕ) (s : Bool) (ω : Inputs) (h : p ∈ S) :
    (complete Λ s S ω).1 p.1 p.2 = ω.1 p.1 p.2 := by simp [complete,mix,h]

theorem complete_shift (Λ : ℕ) (s : Bool) (ω : Inputs) (h : ∀ z, z ∈ S ↔ z+p ∈ T) :
    complete Λ s S (shift p ω) = shift p (complete Λ s T ω) := by
  refine Prod.ext ?_ rfl
  funext j x
  change (if (j,x) ∈ S then _ else _) =
    (if (j,x)+p ∈ T then _ else _)
  rw [h]
  rfl

end
end KPZ.Sharp.Packing
