module

public import KPZ.Triangle.Density

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k n m r : ℕ} {u v a b : ℝ} {z : Environment}
variable {p q : Node n} {x y : Table n}

def region (n : ℕ) (u : ℝ) : Set (Table n) := Ici 0 ∩ {x | value x ≤ u}

theorem measurable_region (n : ℕ) (u : ℝ) : MeasurableSet (region n u) :=
  isClosed_Ici.measurableSet.inter (measurableSet_le
    (continuous_value n).measurable measurable_const)

theorem flat_integral (m : ℕ) (u : ℝ) :
    field.real {z | flat m z + 4*m ≤ u} =
      ∫ x in region (2*m) u, exp (-∑ p, x p) := by
  let A := {x : Table (2*m) | value x ≤ u}
  have ha : MeasurableSet A := measurableSet_le (continuous_value _).measurable measurable_const
  have he : {z | flat m z + 4*m ≤ u} = weights m ⁻¹' A := by
    ext z
    simp only [A,mem_preimage,mem_ofPred_eq,value_weights]
  rw [he,(weights_law m).measureReal_preimage ha.nullMeasurableSet,product_integral ha]
  rfl

theorem region_iff (x : Table n) (u : ℝ) :
    x ∈ region n u ↔ 0 ≤ x ∧ ∀ l, Route n 0 0 l → total x l ≤ u := by
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h _ hl => (hl.le_score x).trans h
  intro h
  obtain ⟨l,hl,he⟩ := score_route x n 0 0
  exact he.ge.trans (h l hl)

end
end KPZ.Triangle
