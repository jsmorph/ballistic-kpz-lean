module

public import KPZ.Triangle.Basic

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {n : ℕ}

def Increasing (x : Table n) : Prop :=
  (∀ p, 0 ≤ x p) ∧ ∀ i j, i+j+1 < n →
    read x i j ≤ read x (i+1) j ∧ read x i j ≤ read x i (j+1)

def pattern (n : ℕ) (u : ℝ) : Set (Table n) := {x | Increasing x ∧ ∀ p, x p ≤ u}

def alternating (x : Table n) :=
  ∑ p, if (p.1.1+p.1.2+1)%2 = n%2 then x p else -x p

theorem measurableSet_pattern (n : ℕ) (u : ℝ) : MeasurableSet (pattern n u) := by
  unfold pattern Increasing
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine ((MeasurableSet.iInter fun p =>
    measurableSet_le measurable_const (measurable_pi_apply p)).inter ?_).inter
      (MeasurableSet.iInter fun p => measurableSet_le (measurable_pi_apply p) measurable_const)
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  exact MeasurableSet.iInter fun _ => (measurableSet_le (continuous_read n i j).measurable
      (continuous_read n (i+1) j).measurable).inter
      (measurableSet_le (continuous_read n i j).measurable (continuous_read n i (j+1)).measurable)

@[fun_prop] theorem continuous_alternating (n : ℕ) :
    Continuous (alternating (n := n)) := by
  unfold alternating
  refine continuous_finsetSum _ (fun i _ => ?_)
  split <;> fun_prop

end
end KPZ.Triangle
