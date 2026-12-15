module

public import KPZ.Triangle.Sites

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}
variable {t : Table (2*m)} {w : Strip m} {x : Row m}

def entry (x : Row m) (w : Strip m) (i j : ℕ) :=
  if h : i = j ∧ i < m then x ⟨i,h.2⟩
  else if h : i < j ∧ i+j < 2*m then w ⟨(i,j),h⟩ else 0

theorem entry_diag (x : Row m) (w : Strip m) (hi : i < m) :
    entry x w i i = x ⟨i,hi⟩ := by simp [entry,hi]

theorem entry_side (x : Row m) (w : Strip m) (p : Side m) :
    entry x w p.1.1 p.1.2 = w p := by
  simp [entry,p.property.1.ne,p.property]

theorem entry_first (x : Row (m+1)) (w : Strip (m+1)) (i : Fin (m+1)) :
    entry x w i (i+1) = w (first i) := entry_side x w (first i)

theorem entry_shift (x : Row (m+1)) (w : Strip (m+1))
    (hi : i ≤ j) (hj : i+j < 2*m) :
    entry (w ∘ second) (w ∘ past) i j = entry x w i (j+2) := by
  rcases hi.eq_or_lt with rfl|h
  · have ha : i < m := by omega
    rw [entry_diag _ _ ha]
    exact (entry_side x w (second ⟨i,ha⟩)).symm
  let p : Side m := ⟨(i,j),h,hj⟩
  exact (entry_side _ _ p).trans (entry_side x w (past p)).symm

@[fun_prop] theorem continuous_entry (x : Row m) (i j : ℕ) :
    Continuous (fun w : Strip m => entry x w i j) := by
  unfold entry
  split_ifs <;> fun_prop

structure Fan (u : ℝ) (x : Row m) (w : Strip m) : Prop where
  bounded : ∀ i j, i ≤ j → i+j < 2*m → entry x w i j ∈ Icc 0 u
  east : ∀ i j, i ≤ j → i+j+1 < 2*m → entry x w i j ≤ entry x w i (j+1)
  south : ∀ i j, i < j → i+j+1 < 2*m → entry x w i j ≤ entry x w (i+1) j

def fan (u : ℝ) (x : Row m) := {w | Fan u x w}

theorem Fan.bound (h : Fan u x w) (p : Side m) : w p ∈ Icc 0 u := by
  rw [← entry_side x w p]
  exact h.bounded _ _ p.2.1.le p.2.2

theorem Fan.center_bound (h : Fan u x w) (i : Fin m) : x i ∈ Icc 0 u := by
  simpa only [entry_diag x w i.isLt] using h.bounded i i le_rfl (by omega)

theorem Fan.ordered (h : Fan u x w) : x ∈ Ordered m u := by
  refine ⟨?_,h.center_bound⟩
  cases m with
  | zero => intro i;exact Fin.elim0 i
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have he := (h.east i i le_rfl (by omega)).trans
      (h.south i (i+1) (by omega) (by omega))
    rwa [entry_diag x w (show i.val < m+1 by omega),
      entry_diag x w (show i.val+1 < m+1 by omega)] at he

theorem measurable_fan (x : Row m) (u : ℝ) : MeasurableSet (fan u x) := by
  have he : fan u x =
      {w : Strip m | (∀ i j, i ≤ j → i+j < 2*m → entry x w i j ∈ Icc 0 u) ∧
        (∀ i j, i ≤ j → i+j+1 < 2*m → entry x w i j ≤ entry x w i (j+1)) ∧
        (∀ i j, i < j → i+j+1 < 2*m → entry x w i j ≤ entry x w (i+1) j)} := by
    ext w
    exact ⟨fun h => ⟨h.bounded,h.east,h.south⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he]
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (continuous_entry x i j).measurable measurableSet_Icc).inter ?_
  refine MeasurableSet.inter ?_ ?_ <;>
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (continuous_entry _ _ _).measurable (continuous_entry _ _ _).measurable

end
end KPZ.Triangle
