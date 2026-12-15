module

public import KPZ.TriangleRSK.Step

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

private theorem before_shift (h : i+j ≤ k) (x : Table n) :
    lower (shift k x) i j = lower x i j :=
  lower_congr fun _ _ he => shift_old (by omega) _

theorem Placed.add (hk : k<n) (h : Placed k x) : Placed (k+1) (shift k x) := by
  have hh (i j : ℕ) (hij : i+j<k+1) : lower (shift k x) i j ≤ read (shift k x) i j := by
    rw [before_shift (by omega)]
    by_cases he : i+j=k
    · rw [shift_new hk he]
      have h₁ : 0 ≤ read x i j := by
        rw [read,dite_eq_left (he.trans_lt hk)]
        exact h.1 _
      exact le_add_of_nonneg_left h₁
    · rw [shift_old he]
      exact h.below (by omega)
  constructor
  · intro p
    rw [← read_eq (shift k x) p]
    by_cases he : p.1.1+p.1.2=k
    · rw [shift_new hk he,read_eq]
      exact add_nonneg (h.1 _) (lower_nonneg h.1 _ _)
    rw [shift_old he,read_eq]
    exact h.1 _
  · intro i j hij
    exact le_min ((down _ _ _).trans (hh (i+1) j (by omega)))
      ((right _ _ _).trans (hh i (j+1) (by omega)))

theorem Placed.remove (hk : k<n) (h : Placed (k+1) (shift k x)) : Placed k x := by
  constructor
  · intro p
    by_cases he : p.1.1+p.1.2=k
    · have hh := h.below (he.trans_lt (Nat.lt_succ_self _))
      rw [before_shift he.le,shift_new hk he,read_eq] at hh
      exact nonneg_of_le_add_left hh
    have hh := h.1 p
    rw [← read_eq (shift k x) p,shift_old he,read_eq] at hh
    exact hh
  · intro i j hij
    have hh := h.2 i j (by omega)
    unfold upper at *
    rwa [shift_old (by omega),shift_old (by omega),shift_old (by omega)] at hh

theorem Placed.mirror (hk : k<n) (h : Placed (k+1) x) : Placed (k+1) (reflect k x) := by
  have bound (a b : ℕ) (ha : selected k a b) :
      lower x a b ≤ read (reflect k x) a b ∧ read (reflect k x) a b ≤ upper x a b := by
    rw [reflect_new hk ha]
    have hl := h.below (ha.1.trans (Nat.lt_succ_self _))
    have hu := h.2 a b (Nat.succ_lt_succ ha.1)
    constructor <;> linarith only [hl,hu]
  have left (a b : ℕ) (ha : a+b≤k) : lower x a b ≤ read (reflect k x) a b := by
    by_cases he : selected k a b
    · exact (bound a b he).1
    rw [reflect_old he]
    exact h.below (by omega)
  constructor
  · intro p
    rw [← read_eq (reflect k x) p]
    by_cases he : selected k p.1.1 p.1.2
    · exact (lower_nonneg h.1 _ _).trans (bound _ _ he).1
    rw [reflect_old he,read_eq]
    exact h.1 _
  · intro i j hij
    by_cases he : selected k i j
    · have hu : upper (reflect k x) i j = upper x i j := by
        unfold selected at he
        exact upper_congr fun _ _ hh => reflect_old (by unfold selected; omega) _
      rw [hu]
      exact (bound _ _ he).2
    rw [reflect_old he]
    exact le_min ((down _ _ _).trans (left (i+1) j (by omega)))
      ((right _ _ _).trans (left i (j+1) (by omega)))

theorem placed_step (hk : k<n) (x : Table n) : Placed (k+1) (step k x) ↔ Placed k x := by
  constructor
  · intro h
    have hh := h.mirror hk
    rw [step_apply] at hh
    change Placed (k+1) (reflectRow k (reflectRow k (shift k x))) at hh
    rw [reflectRow_twice k _] at hh
    exact hh.remove hk
  · exact fun h => (h.add hk).mirror hk

theorem placed_stages (hk : k ≤ n) (x : Table n) :
    Placed k (stages n k x) ↔ ∀ p, 0 ≤ x p := by
  induction k with
  | zero => exact placed_zero
  | succ k ih => rw [stages_succ,placed_step hk,ih (by omega)]

theorem increasing (x : Table n) : Increasing (stages n n x) ↔ ∀ p, 0 ≤ x p :=
  placed_all.symm.trans (placed_stages le_rfl x)

end RSK

end
end KPZ.Triangle
