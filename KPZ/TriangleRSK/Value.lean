module

public import KPZ.TriangleRSK.Interlace

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

private def bound (k : ℕ) (x : Table n) (u : ℝ) :=
  ∀ i j, i+j=k → lower (stages n k x) i j + score x (n-k) i j ≤ u

private theorem advance (hk : k < n) (x : Table n) (h : i+j=k) :
    lower (stages n k x) i j + score x (n-k) i j =
    max (read (stages n (k+1) x) i j + score x (n-(k+1)) (i+1) j)
      (read (stages n (k+1) x) i j + score x (n-(k+1)) i (j+1)) := by
  rw [show n-k = n-(k+1)+1 by omega,score,stages_succ,step_new hk h,stages_free h.ge,
    max_add_add_left]
  ring

private theorem shift_bound (hk : k<n) : bound k x u ↔ bound (k+1) x u := by
  constructor
  · intro hb i j hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have h : 0+j=k := by omega
        exact (max_le_iff.mp ((advance hk x h) ▸ hb 0 j h)).2
    | succ i =>
      cases j with
      | zero =>
        have h : i+0=k := by omega
        exact (max_le_iff.mp ((advance hk x h) ▸ hb i 0 h)).1
      | succ j =>
        have h₁ : i+(j+1)=k := by omega
        have h₂ : i+1+j=k := by omega
        rw [lower,← max_add_add_right]
        exact max_le (max_le_iff.mp ((advance hk x h₁) ▸ hb _ _ h₁)).1
          (max_le_iff.mp ((advance hk x h₂) ▸ hb _ _ h₂)).2
  · intro hb i j hij
    rw [advance hk x hij]
    exact max_le ((add_le_add (down _ i j) le_rfl).trans (hb _ _ (by omega)))
      ((add_le_add (right _ i j) le_rfl).trans (hb _ _ (by omega)))

private theorem bound_iff (hk : k ≤ n) : bound k x u ↔ value x ≤ u := by
  induction k with
  | zero =>
    constructor
    · intro h
      simpa [lower,value] using h 0 0 rfl
    · rintro h i j he
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp he
      simpa [lower,value] using h
  | succ k ih => exact (shift_bound hk).symm.trans (ih (by omega))

private theorem bound_top (h : Placed n x) (hl : ∀ i j, i+j=n → lower x i j ≤ u)
    (hr : i+j+r=n) (hp : 0<r) : read x i j ≤ u := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact (down x i j).trans (hl _ _ (by omega))
    | succ r =>
      exact ((h.2 i j (by omega)).trans (min_le_left _ _)).trans (ih (i := i+1) (by omega) (by omega))

theorem value_iff (hx : ∀ p, 0 ≤ x p) (hu : 0 ≤ u) :
    value x ≤ u ↔ ∀ p, stages n n x p ≤ u := by
  rw [← bound_iff (k := n) le_rfl]
  simp only [bound,Nat.sub_self,score,add_zero]
  constructor
  · intro h p
    rw [← read_eq (stages n n x) p]
    have hp := p.property
    exact bound_top ((placed_stages le_rfl x).mpr hx) h
      (r := n-(p.1.1+p.1.2)) (by omega) (by omega)
  · intro h i j hij
    have hh (a b : ℕ) (hab : a+b<n) : read (stages n n x) a b ≤ u := by
      rw [read,dite_eq_left hab]
      exact h _
    cases i <;> cases j <;> rw [lower]
    · exact hu
    · exact hh _ _ (by omega)
    · exact hh _ _ (by omega)
    · exact max_le (hh _ _ (by omega)) (hh _ _ (by omega))

end RSK

end
end KPZ.Triangle
