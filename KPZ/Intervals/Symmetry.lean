module

public import KPZ.Intervals.Cells
public import KPZ.Reversal.Scores

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def timeShift (a : ℝ) (ρ : Timeline) (q : Interval) := ρ (q.1+a,q.2+a)
def backwards (ρ : Timeline) (q : Interval) := reverse (ρ (-q.2,-q.1))
def spaceMap (e : ℤ ≃ ℤ) (ρ : Timeline) (q : Interval) := relabel e (ρ q)

@[simp] theorem backwards_backwards (ρ : Timeline) : backwards (backwards ρ) = ρ := by
  funext q B
  simp [backwards,reverse]

theorem timeShift_law (a : ℝ) : MeasurePreserving (timeShift a) process process := by
  apply process_of_law
  · exact Measurable.of_eval fun _ => measurable_pi_apply _
  · exact fun h => inactive (add_le_add_left h a)
  · exact fun h g => concat (add_le_add_left h a) (add_le_add_left g a)
  intro S
  let f : cells S → Interval := fun q => (q.val.1+a,q.val.2+a)
  have hp (q : cells S) : (f q).1 < (f q).2 := add_lt_add_left (cells_pos S q) _
  have hd : Separated f := fun _ _ h => (cells_separated S h).imp
    (fun e => add_le_add_left e a) (fun e => add_le_add_left e a)
  have he (q : cells S) : duration (f q).1 (f q).2 = duration q.val.1 q.val.2 := by
    simp [duration,f]
  have hu := independent_law hp hd
  simp_rw [he] at hu
  exact hu

theorem reverse_join (ω η : Slice) : reverse (join (ω,η)) = join (reverse η,reverse ω) := by
  funext B
  simp [reverse,join]

theorem backwards_law : MeasurePreserving backwards process process := by
  apply process_of_law
  · exact Measurable.of_eval fun _ => measurable_reverse.comp (measurable_pi_apply _)
  · intro s t h
    filter_upwards [inactive (neg_le_neg h)] with ρ he
    simp [backwards,he]
    rfl
  · intro s t u h g
    filter_upwards [concat (neg_le_neg g) (neg_le_neg h)] with ρ he
    simp [backwards,he,reverse_join]
  intro S
  let f : cells S → Interval := fun q => (-q.val.2,-q.val.1)
  have hp (q : cells S) : (f q).1 < (f q).2 := neg_lt_neg (cells_pos S q)
  have hd : Separated f := fun _ _ h => (cells_separated S h).symm.imp neg_le_neg neg_le_neg
  have he (q : cells S) : duration (f q).1 (f q).2 = duration q.val.1 q.val.2 := by
    simp [duration,f,sub_eq_add_neg,add_comm]
  have hu := independent_law hp hd
  simp_rw [he] at hu
  exact (measurePreserving_pi _ _ (f := fun _ => reverse)
    (fun _ => reverse_clocks _)).comp hu

theorem relabel_join (e : ℤ ≃ ℤ) (ω η : Slice) :
    relabel e (join (ω,η)) = join (relabel e ω,relabel e η) := by
  funext B
  simp [relabel,join]

theorem spaceMap_law (e : ℤ ≃ ℤ) : MeasurePreserving (spaceMap e) process process := by
  apply process_of_law
  · exact Measurable.of_eval fun _ => (relabel_clocks e 0).measurable.comp (measurable_pi_apply _)
  · intro s t h
    filter_upwards [inactive h] with ρ he
    simp [spaceMap,he]
    rfl
  · intro s t u h g
    filter_upwards [concat h g] with ρ he
    simp [spaceMap,he,relabel_join]
  intro S
  exact (measurePreserving_pi _ _ (f := fun _ => relabel e)
    (fun _ => relabel_clocks e _)).comp (cells_law S)

theorem reversal {ι : Type*} [Countable ι] (q : ι → Interval) :
    ∀ᵐ ρ ∂process, ∀ i x y, prospectiveScore x y (ρ (q i)) =
      prospectiveScore y x (backwards ρ (-(q i).2,-(q i).1)) := by
  simpa only [backwards,neg_neg,Prod.mk.eta] using score_reversal_family
    (X := fun i (ρ : Timeline) => ρ (q i)) (t := fun i => duration (q i).1 (q i).2)
    (fun i => clock_law _ _)

end
end KPZ.Intervals
