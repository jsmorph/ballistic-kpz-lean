module

public import KPZ.Response.ClockSwap
public import KPZ.Response.CenterFrame

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

abbrev Points := Sample × Sample
abbrev pairLaw (N : ℝ≥0) := (markedLaw N).prod (markedLaw N)
abbrev freshLaw := law.prod law

def group (p : Points) : (Center × Center) × Pair := ((p.1.1,p.2.1),p.1.2,p.2.2)

def packPair (p : (Center × Center) × Pair) : Points := ((p.1.1,p.2.1),p.1.2,p.2.2)

def exchange (S : Set Tile) (p : Points) : Points :=
  packPair ((group p).1,swap S (group p).2)

def replace (S : Set Tile) (p : Points) (q : Pair) : Points :=
  packPair ((group p).1,refill S (group p).2 q)

theorem group_law (N : ℝ≥0) :
    MeasurePreserving group (pairLaw N) (((centers N).prod (centers N)).prod freshLaw) :=
  exchange_products _ _ _ _

theorem packPair_law (N : ℝ≥0) :
    MeasurePreserving packPair (((centers N).prod (centers N)).prod freshLaw) (pairLaw N) :=
  exchange_products _ _ _ _

theorem exchange_law (N : ℝ≥0) (S : Set Tile) :
    MeasurePreserving (exchange S) (pairLaw N) (pairLaw N) :=
  (packPair_law N).comp (((MeasurePreserving.id _).prod (swap_law S)).comp (group_law N))

theorem replace_law (N : ℝ≥0) (S : Set Tile) :
    MeasurePreserving (Function.uncurry (replace S)) ((pairLaw N).prod freshLaw) (pairLaw N) :=
  (packPair_law N).comp (((MeasurePreserving.id _).prod (refill_law S)).comp
    ((measurePreserving_prodAssoc _ _ _).comp
      ((group_law N).prod (MeasurePreserving.id freshLaw))))

@[fun_prop] theorem measurable_exchange (S : Set Tile) : Measurable (exchange S) :=
  (exchange_law 1 S).measurable

@[fun_prop] theorem measurable_replace (S : Set Tile) :
    Measurable (Function.uncurry (replace S)) :=
  (replace_law 1 S).measurable

@[simp] theorem pack_group (p : Points) : packPair (group p) = p := rfl
@[simp] theorem group_pack (p : (Center × Center) × Pair) : group (packPair p) = p := rfl
@[simp] theorem exchange_first (S : Set Tile) (p : Points) : (exchange S p).1.1 = p.1.1 := rfl
@[simp] theorem exchange_second (S : Set Tile) (p : Points) : (exchange S p).2.1 = p.2.1 := rfl
@[simp] theorem replace_first (S : Set Tile) (p : Points) (q : Pair) :
    (replace S p q).1.1 = p.1.1 := rfl
@[simp] theorem replace_second (S : Set Tile) (p : Points) (q : Pair) :
    (replace S p q).2.1 = p.2.1 := rfl

@[simp] theorem exchange_twice (S : Set Tile) (p : Points) : exchange S (exchange S p) = p := by
  simp only [exchange,group_pack,swap_involutive S (group p).2]
  rfl

theorem replace_exchange (S T : Set Tile) (p : Points) (q : Pair) :
    replace S (exchange T p) (swap T q) = exchange T (replace S p q) := by
  simp only [exchange,replace,group_pack,refill_swap]

theorem replace_inside {S T : Set Tile} (h : T ⊆ S) (p : Points) (q : Pair) :
    replace S (exchange T p) q = replace S p q := by
  simp only [exchange,replace,group_pack,refill_inside h]

theorem replace_fixed (S : Set Tile) (p : Points) (q u : Pair) :
    replace S (replace S p q) u = replace S p u := by
  have he (a b c : Input) : fill S (fill S a b) c = fill S a c := by
    funext i
    by_cases hi : i ∈ S <;> simp [fill,hi]
  simp only [replace,group_pack,refill,he]

def SameOutside (S : Set Tile) (p q : Points) : Prop :=
  p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 ∧ Set.EqOn p.1.2 q.1.2 Sᶜ ∧ Set.EqOn p.2.2 q.2.2 Sᶜ

theorem SameOutside.replace_eq {S : Set Tile} {p q : Points} (h : SameOutside S p q) (u : Pair) :
    replace S p u = replace S q u := by
  have he {y w : Input} (a : Input) (hy : Set.EqOn y w Sᶜ) :
      fill S y a = fill S w a := by
    funext i
    by_cases hi : i ∈ S
    · simp [fill,hi]
    · rw [fill_outside hi,fill_outside hi,hy hi]
  exact Prod.ext (Prod.ext h.1 (he u.1 h.2.2.1)) (Prod.ext h.2.1 (he u.2 h.2.2.2))

end Coordinates

end Response

end
end KPZ
