module

public import KPZ.TriangleRSK.Moves

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

theorem shift_new (hk : k<n) (h : i+j=k) (x : Table n) :
    read (shift k x) i j = read x i j + lower x i j := by
  have hi : i+j<n := by omega
  rw [read,dite_eq_left hi,read,dite_eq_left hi]
  exact ite_eq_left (show row k (⟨(i,j),hi⟩ : Node n) from h)

theorem shift_old (h : i+j≠k) (x : Table n) : read (shift k x) i j = read x i j :=
  outside fun hi => ite_eq_right (show ¬ row k (⟨(i,j),hi⟩ : Node n) from h)

theorem reflect_new (hk : k<n) (h : selected k i j) (x : Table n) :
    read (reflect k x) i j = lower x i j + upper x i j - read x i j := by
  have hi : i+j<n := h.1.trans hk
  rw [read,dite_eq_left hi,read,dite_eq_left hi]
  exact ite_eq_left (show earlier k (⟨(i,j),hi⟩ : Node n) from h)

theorem reflect_old (h : ¬ selected k i j) (x : Table n) :
    read (reflect k x) i j = read x i j :=
  outside fun hi => ite_eq_right (show ¬ earlier k (⟨(i,j),hi⟩ : Node n) from h)

theorem step_apply (k : ℕ) (x : Table n) : step k x = reflect k (shift k x) := rfl

theorem step_new (hk : k<n) (h : i+j=k) (x : Table n) :
    read (step k x) i j = read x i j + lower x i j := by
  rw [step_apply,reflect_old (by unfold selected; omega),shift_new hk h]

theorem step_old (hle : i+j ≠ k) (hs : ¬ selected k i j) (x : Table n) :
    read (step k x) i j = read x i j := by
  rw [step_apply,reflect_old hs,shift_old hle]

theorem step_reflect (hk : k<n) (h : selected k i j) (x : Table n) :
    read (step k x) i j = lower x i j + upper x i j - read x i j := by
  unfold selected at h
  have hl : lower (shift k x) i j = lower x i j :=
    lower_congr fun _ _ he => shift_old (by omega) _
  have hu : upper (shift k x) i j = upper x i j :=
    upper_congr fun _ _ he => shift_old (by omega) _
  rw [step_apply,reflect_new hk h,hl,hu,shift_old h.1.ne]

theorem stages_succ (k : ℕ) (x : Table n) : stages n (k+1) x = step k (stages n k x) := rfl

theorem stages_free (h : k ≤ i+j) (x : Table n) : read (stages n k x) i j = read x i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stages_succ,step_old (by omega) (by unfold selected; omega),ih (by omega)]

end RSK

end
end KPZ.Triangle
