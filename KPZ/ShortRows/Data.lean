module

public import KPZ.Response.AnnulusWalk
public import KPZ.Response.LocalExchange

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Response Response.Coordinates Response.Coordinates.Band

/-- Endpoints in lattice units and offsets in units of β(r). -/
structure Data (ι : Type) (r : ℝ≥0) (D δ : ℝ) where
  start : ι → ℤ
  stop : ι → ℤ
  offset : ι → ℝ
  start_le : ∀ i, |(start i:ℝ)| ≤ D*spatialWidth r
  stop_le : ∀ i, |(stop i:ℝ)| ≤ D*spatialWidth r
  offset_le : ∀ i, |offset i| ≤ D
  order : ∀ i j, i ≠ j →
    ((start i:ℝ) + δ*spatialWidth r ≤ start j ∧
      (stop i:ℝ) + δ*spatialWidth r ≤ stop j) ∨
    ((start j:ℝ) + δ*spatialWidth r ≤ start i ∧
      (stop j:ℝ) + δ*spatialWidth r ≤ stop i)

variable {ι : Type} {r : ℝ≥0} {D δ : ℝ}

/-- The first and last contacts of a profitable path with the changed boxes. -/
def Located (d : Data ι r D δ) (u v s e a b : ℝ) (x z : ℤ) (g : ℝ) :=
  ∃ i, a-u ≤ e*r ∧ v-b ≤ e*r ∧
    |(x:ℝ)-d.start i| ≤ e*spatialWidth r ∧ |(z:ℝ)-d.stop i| ≤ e*spatialWidth r ∧
    g ≤ (s-d.offset i+e)*beta r

/-- The short-row bounds used in the matching argument.  The two cut times
separate the unchanged prefix and suffix from the part scored on the new row. -/
structure Outcome (d : Data ι r D δ) (S : Set ℝ) (u v s H e : ℝ) (y z : Input) : Prop where
  crossing : ∀ i, ∃ p, Segment (read z u v) (d.start i) p ∧ endpoint (d.start i) p = d.stop i ∧
    (s-d.offset i-e)*beta r ≤ earned u v p
  trace : ∀ ⦃x w⦄, Segment (read z u v) x w → Segment (read y u v) x w ∨
    ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ ∃ i j : ℤ, ∃ p f q : List Move,
      w = p++f++q ∧ Segment (read y u a) x p ∧ endpoint x p = i ∧
      Segment (read z a b) i f ∧ endpoint i f = j ∧ Segment (read y b v) j q ∧
      |(i:ℝ)| ≤ (D+1)*spatialWidth r ∧ |(j:ℝ)| ≤ (D+1)*spatialWidth r ∧
      ((s-H)*beta r ≤ earned a b f → Located d u v s e a b i j (earned a b f))

end
end KPZ.ShortRows
