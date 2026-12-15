module

public import KPZ.SelectedPaths.Arms.Position
public import KPZ.Sharp.Packing.Seeds

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}

open Sharp.Packing ProbabilityTheory

def code (i : ℤ) (n : ℕ) := Encodable.encode (i,n)

def ink (i : ℤ) (ω : Inputs) : Inputs := (ω.1,stream (code i) ω.2)

theorem code_injective (i : ℤ) : Function.Injective (code i) := by
  intro j k h
  exact congrArg Prod.snd (Encodable.encode_injective h : (i,j) = (i,k))

theorem ink_law (Λ : ℕ) (i : ℤ) : MeasurePreserving (ink i) (inputs Λ) (inputs Λ) :=
  (MeasurePreserving.id _).prod (stream_law (code_injective i))

abbrev Triple := Environment × Labels × Labels

def split (i j : ℤ) (ω : Inputs) : Triple :=
  (ω.1,stream (code i) ω.2,stream (code j) ω.2)

def privateLaw (Λ : ℕ) := (world Λ).prod (labels.prod labels)

instance (Λ : ℕ) : IsProbabilityMeasure (privateLaw Λ) := by unfold privateLaw; infer_instance

theorem split_law (Λ : ℕ) (h : i ≠ j) :
    MeasurePreserving (split i j) (inputs Λ) (privateLaw Λ) := by
  have hi := stream_law (code_injective i)
  have hj := stream_law (code_injective j)
  have hh : IndepFun (stream (code i)) (stream (code j)) labels :=
    stream_independent fun k l he => h
      (congrArg Prod.fst (Encodable.encode_injective he : (i,k) = (j,l)))
  have hm : MeasurePreserving (fun y => (stream (code i) y,stream (code j) y)) labels
      (labels.prod labels) :=
    ⟨hi.measurable.prodMk hj.measurable,
      (hh.map_prod_eq_prod_map_map hi.measurable.aemeasurable hj.measurable.aemeasurable).trans
        (by rw [hi.map_eq,hj.map_eq])⟩
  exact (MeasurePreserving.id _).prod hm

def printed (c : Setup) (i : ℤ) : Rule c.f where
  site ω := c.r.site (ink i ω)
  measurable j := (c.r.measurable j).comp (ink_law c.Λ i).measurable
  steps ω := c.r.steps (ink i ω)
  tracks ω := c.r.tracks (ink i ω)
  periodic ω j := c.r.periodic (ink i ω) j
  locality ω η j h := c.r.locality (ink i ω) (ink i η) j fun x hx =>
    ⟨(h x hx).1,funext fun n => congrFun (h x hx).2 (code i n)⟩

def coloured (c : Setup) (i : ℤ) (s : Bool) : Label c.f := ⟨printed c i,s⟩

theorem printed_mean (c : Setup) (i : ℤ) : (printed c i).mean c.Λ ≤ c.β :=
  (integral_preserving (ink_law c.Λ i) (c.r.charge_regular _ _ _).1).le.trans c.mean

theorem coloured_site (c : Setup) (i : ℤ) (a : Point) (ω : Inputs) :
    ((coloured c i true).route a).site ω = ((c.label true).route a).site (ink i ω) := rfl

theorem coloured_raw (c : Setup) (i : ℤ) (s : Bool) (a : Point) (ω : Inputs) :
    rawMark c.Λ c.r (coloured c i s) a ω = rawMark c.Λ c.r (c.label s) a (ink i ω) := by
  have he : (coloured c i s).rule.site (Road.shift a ω) 0 =
      (c.label s).rule.site (Road.shift a (ink i ω)) 0 := by cases s <;> rfl
  rw [rawMark,rawMark,he]
  exact raw_bits c.scale _ _ _ _ _ fun _ _ => rfl

theorem coloured_G (c : Setup) (i : ℤ) (a : Point) (ω : Inputs) :
    G c.Λ c.r (coloured c i true) a ω = G c.Λ c.r (c.label true) a (ink i ω) := by
  rw [G,G,coloured_raw,show (coloured c i true).flip = coloured c i false from rfl,coloured_raw]
  rfl

theorem coloured_value (c : Setup) (i : ℤ) (a : Point) (u : Vertex) (ω : Inputs) :
    localValue c.Λ c.r (coloured c i true) a u ω =
      localValue c.Λ c.r (c.label true) a u (ink i ω) := by
  have he : (coloured c i true).anchor a = (c.label true).anchor a := rfl
  rw [localValue,localValue,he,GAt,GAt,Local.bill,Local.bill,coloured_G,coloured_G]
  rfl

end
end KPZ.SelectedPaths.Arms
