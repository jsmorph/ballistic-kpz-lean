module

public import KPZ.TriangleRSK.Basic

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

def lower (x : Table n) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | i+1, 0 => read x i 0
  | 0, j+1 => read x 0 j
  | i+1, j+1 => max (read x i (j+1)) (read x (i+1) j)

def upper (x : Table n) (i j : ℕ) := min (read x (i+1) j) (read x i (j+1))

@[fun_prop] theorem continuous_lower (n i j : ℕ) :
    Continuous (fun x : Table n => lower x i j) := by
  cases i <;> cases j <;> simp only [lower] <;> fun_prop

@[fun_prop] theorem continuous_upper (n i j : ℕ) :
    Continuous (fun x : Table n => upper x i j) := by unfold upper; fun_prop

theorem down (x : Table n) (i j : ℕ) : read x i j ≤ lower x (i+1) j := by
  cases j <;> simp [lower]

theorem right (x : Table n) (i j : ℕ) : read x i j ≤ lower x i (j+1) := by
  cases i <;> simp [lower]

theorem lower_nonneg (h : ∀ p, 0 ≤ x p) (i j : ℕ) : 0 ≤ lower x i j := by
  have hr (a b : ℕ) : 0 ≤ read x a b := by
    unfold read
    split
    · exact h _
    · exact le_rfl
  cases i <;> cases j <;> simp only [lower]
  · exact le_rfl
  · exact hr _ _
  · exact hr _ _
  · exact le_max_of_le_left (hr _ _)

theorem lower_congr (h : ∀ a b : ℕ, a+b+1=i+j → read x a b = read y a b) :
    lower x i j = lower y i j := by
  cases i <;> cases j <;> simp only [lower]
  · exact h _ _ (by omega)
  · exact h _ _ (by omega)
  · rw [h _ _ (by omega),h _ _ (by omega)]

theorem upper_congr (h : ∀ a b : ℕ, a+b=i+j+1 → read x a b = read y a b) :
    upper x i j = upper y i j := by
  unfold upper
  rw [h _ _ (by omega),h _ _ (by omega)]

def Placed (k : ℕ) (x : Table n) : Prop :=
  (∀ p, 0 ≤ x p) ∧ ∀ i j, i+j+1 < k → read x i j ≤ upper x i j

theorem placed_zero : Placed 0 x ↔ ∀ p, 0 ≤ x p := by simp [Placed]

theorem placed_all : Placed n x ↔ Increasing x := by
  simp only [Placed,Increasing,upper,le_min_iff]

theorem Placed.below (h : Placed k x) (hij : i+j<k) : lower x i j ≤ read x i j := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      rw [lower]
      unfold read
      split
      · exact h.1 _
      · exact le_rfl
    | succ j => exact (h.2 0 j (by omega)).trans (min_le_right _ _)
  | succ i =>
    cases j with
    | zero => exact (h.2 i 0 (by omega)).trans (min_le_left _ _)
    | succ j =>
      exact max_le ((h.2 i (j+1) (by omega)).trans (min_le_left _ _))
        ((h.2 (i+1) j (by omega)).trans (min_le_right _ _))

end RSK

end
end KPZ.Triangle
