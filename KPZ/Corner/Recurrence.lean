module

public import KPZ.Corner.Moving
public import KPZ.Corner.Completion.Finish

@[expose] public section

namespace KPZ.Corner

noncomputable section

def arrival (x : Cell) (z : Reference.Environment) : ℝ :=
  if x.1 < 0 then 0 else passage x.1.toNat x.2 z

def previous (x : Cell) (z : Reference.Environment) : ℝ :=
  max (arrival (x.1-1,x.2) z) (if x.2 = 0 then 0 else arrival (x.1,x.2-1) z)

@[fun_prop] theorem continuous_arrival (x : Cell) : Continuous (arrival x) := by
  unfold arrival
  split <;> fun_prop

@[fun_prop] theorem continuous_previous (x : Cell) : Continuous (previous x) := by
  unfold previous
  by_cases hx : x.2 = 0 <;> simp only [hx,↓reduceIte] <;> fun_prop

variable {x y : Cell} {z : Reference.Environment} {N : ℕ} {D : Shape}

private theorem passage_nonneg (hz : ∀ i j, 0 ≤ z i j) (m k : ℕ) : 0 ≤ passage m k z := by
  apply le_trans _ (passage_mono hz (Nat.zero_le m) (Nat.zero_le k))
  simpa [passage,Reference.point] using hz (-1) 0

private theorem arrival_nonneg (hz : ∀ i j, 0 ≤ z i j) (x : Cell) : 0 ≤ arrival x z := by
  unfold arrival
  split
  · exact le_rfl
  exact passage_nonneg hz _ _

private theorem arrival_mono (hz : ∀ i j, 0 ≤ z i j) (hx : 0 ≤ x.1) (h : x ≤ y) :
    arrival x z ≤ arrival y z := by
  have hy := hx.trans h.1
  rw [arrival,ite_eq_right hx.not_gt,arrival,ite_eq_right hy.not_gt]
  exact passage_mono hz (Int.toNat_le_toNat h.1) h.2

theorem recurrence (hz : ∀ i j, 0 ≤ z i j) (hx : 0 ≤ x.1) :
    arrival x z = previous x z + z (x.1+x.2-1) x.1 := by
  obtain ⟨i,k⟩ := x
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, i = m := ⟨i.toNat,(Int.toNat_of_nonneg hx).symm⟩
  cases m <;> cases k
  · simp [arrival,previous,passage,Reference.point]
  · rename_i k
    simp [previous,arrival,max_eq_right (passage_nonneg hz 0 k)]
    unfold passage
    simp only [Nat.zero_add]
    rw [Reference.point]
    simp
    linarith only
  · rename_i m
    simp [previous,arrival,show ¬(m:ℤ)+1 < 0 by omega,show ¬(m:ℤ) < 0 by omega,
      max_eq_left (passage_nonneg hz m 0)]
    unfold passage
    simp only [Nat.add_zero]
    rw [Reference.point]
    simp [show (m:ℤ)+1 ≠ 0 by omega]
    linarith only
  · rename_i m k
    simp [previous,arrival,show ¬(m:ℤ)+1 < 0 by omega,show ¬(m:ℤ) < 0 by omega]
    unfold passage
    rw [show m+1+(k+1) = m+1+k+1 by omega,show m+(k+1) = m+1+k by omega]
    rw [Reference.point]
    push_cast
    split_ifs with he he
    · omega
    · omega
    rw [add_sub_cancel_right,show (m:ℝ)+(k+1)=m+1+k by ring,
      max_add_add_right,max_add_add_left,show (m:ℤ)+1+(k+1)-1=m+1+k by omega]
    linarith only

private theorem previous_nonneg (hz : ∀ i j, 0 ≤ z i j) (x : Cell) : 0 ≤ previous x z :=
  le_max_of_le_left (arrival_nonneg hz _)

theorem previous_bounds (hz : ∀ i j, 0 ≤ z i j)
    (hD : Fits (fun _ => 0) N D) (hx : x ∈ D) :
    0 ≤ previous x z ∧ previous x z ≤ finish arrival (D.erase x) z := by
  have pred (y : Cell) (hy : y ≤ x) (hne : y ≠ x) :
      arrival y z ≤ finish arrival (D.erase x) z := by
    rcases lt_or_ge y.1 0 with h|h
    · rw [arrival,ite_eq_left h]
      exact finish_nonneg _ _ _
    exact le_finish _ _ (Finset.mem_erase.mpr ⟨hne,hD.2 x hx y hy h⟩)
  refine ⟨previous_nonneg hz x,max_le (pred _ ⟨by dsimp; omega,le_rfl⟩ ?_) ?_⟩
  · intro he
    have := congrArg Prod.fst he
    simp at this
  split
  next => exact finish_nonneg _ _ _
  next ht =>
    apply pred (x.1,x.2-1) ⟨le_rfl,Nat.sub_le _ _⟩
    intro he
    have := congrArg Prod.snd he
    dsimp at this
    omega

theorem arrival_pos (hz : ∀ i j, 0 < z i j) (hx : 0 ≤ x.1) : 0 < arrival x z := by
  have hn := fun i j => (hz i j).le
  rw [recurrence hn hx]
  exact add_pos_of_nonneg_of_pos (previous_nonneg hn _) (hz _ _)

theorem arrival_lt (hz : ∀ i j, 0 < z i j) (hx : 0 ≤ x.1) (h : x < y) :
    arrival x z < arrival y z := by
  have hn := fun i j => (hz i j).le
  have h₁ := h.le.1
  have h₂ := h.le.2
  rw [recurrence hn (hx.trans h₁)]
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ (hz _ _))
  rcases h₁.eq_or_lt with he|he
  · have hv := h₂.lt_of_ne (fun hs => h.ne (Prod.ext he hs))
    apply le_max_of_le_right
    rw [ite_eq_right (by omega : y.2 ≠ 0)]
    exact arrival_mono hn hx ⟨h₁,by dsimp; omega⟩
  exact le_max_of_le_left (arrival_mono hn hx ⟨by dsimp; omega,h₂⟩)

end
end KPZ.Corner
