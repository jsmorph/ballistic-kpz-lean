module

public import KPZ.Delay.Frontier
public import KPZ.Delay.Contact

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d a x y z j : ℤ} {k l m n : ℕ} {p q r : History} {i : Bool}

structure First (d : ℤ) (i : Bool) (j : ℤ) (p q : History) (k l : ℕ) : Prop where
  jump : Leg p (source d i) j k
  wait : Leg p (source d (!i)) (neighbor i j) l
  ej : best (p ++ j::q) (source d i) = k + best q (neighbor i j)
  ew : best (p ++ j::q) (source d (!i)) = l + best q (neighbor i j)
  strictJump : ¬ Leg p (source d (!i)) j l
  strictWait : ¬ Leg p (source d i) (neighbor i j) k

theorem neighbor_step (i : Bool) (j : ℤ) :
    neighbor i j = j-1 ∨ neighbor i j = j+1 := by cases i <;> simp [neighbor]

theorem First.after (h : First d i j p q k l) : Contact d (p ++ [j]) q := by
  have h₁ := (through_jump h.jump (neighbor_step i j) h.ej).2
  have h₂ := (through_wait h.wait h.ew).2
  exact ⟨neighbor i j,by cases i; exact ⟨h₁,h₂⟩; exact ⟨h₂,h₁⟩⟩

theorem First.strict (h : First d i j p q k l) :
    ¬ Through (source d (!i)) p (j::q) j ∧
      ¬ Through (source d i) p (j::q) (neighbor i j) := by
  have e₁ : best (j::q) j = best q (neighbor i j) := by
    have h₁ := best_continue h.jump (j::q)
    have h₂ : Leg [j] j (neighbor i j) 0 :=
      (Reversal.step_iff _ _ _).mpr (by have := neighbor_step i j; omega)
    have h₃ : 0 + best q (neighbor i j) ≤ best (j::q) j := best_continue h₂ q
    have h₄ := h.ej
    omega
  have e₂ : best (j::q) (neighbor i j) = best q (neighbor i j) := by
    have h₁ := best_continue h.wait (j::q)
    have h₂ : 0 + best q (neighbor i j) ≤ best (j::q) (neighbor i j) :=
      best_continue (Leg.wait [j] _) q
    have h₃ := h.ew
    omega
  constructor
  · rintro ⟨n,hn,e⟩
    exact h.strictJump (leg_reduce hn (by have := h.ew; omega))
  · rintro ⟨n,hn,e⟩
    exact h.strictWait (leg_reduce hn (by have := h.ej; omega))

theorem separated (hd : 0 < d) (hxy : y = x+1) (hx : Through 0 p q x)
    (hy : Through d p q y) (h₁ : ¬Through d p q x) (h₂ : ¬Through 0 p q y) :
    ¬ Contact d p q := by
  rintro ⟨z,hz,hz'⟩
  rcases le_or_gt z x with e|e
  · exact h₁ (hx.cross hz' hd.le e).2
  exact h₂ (hz.cross hy hd.le (by omega)).1

theorem First.before (h : First d i j p q k l) (hd : 0 < d) : ¬ Contact d p (j::q) := by
  have h₁ := (through_jump h.jump (neighbor_step i j) h.ej).1
  have h₂ := (through_wait h.wait h.ew).1
  cases i
  · exact separated hd rfl h₁ h₂ h.strict.1 h.strict.2
  exact separated (x := j-1) hd (by omega) h₂ h₁ h.strict.2 h.strict.1

theorem First.of_paths (hj : Leg p (source d i) j k)
    (hw : Leg p (source d (!i)) (neighbor i j) l)
    (ej : best (p ++ j::q) (source d i) = k + best q (neighbor i j))
    (ew : best (p ++ j::q) (source d (!i)) = l + best q (neighbor i j))
    (h : ¬ Contact d p (j::q)) : First d i j p q k l := by
  refine ⟨hj,hw,ej,ew,?_,?_⟩
  · intro g
    have h₁ := (through_jump hj (neighbor_step i j) ej).1
    have h₂ := (through_jump g (neighbor_step i j) ew).1
    exact h ⟨j,by cases i; exact ⟨h₁,h₂⟩; exact ⟨h₂,h₁⟩⟩
  · intro g
    have h₁ := (through_wait g ej).1
    have h₂ := (through_wait hw ew).1
    exact h ⟨neighbor i j,by cases i; exact ⟨h₁,h₂⟩; exact ⟨h₂,h₁⟩⟩

theorem first_of_contact (hd : 0 < d) (h : Contact d (p ++ [j]) q)
    (g : ¬ Contact d p (j::q)) : ∃ i k l, First d i j p q k l := by
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨x,k,m,hx,hk,hm,ek⟩ := prev_ring hz
  obtain ⟨y,l,n,hy,hl,hn,el⟩ := prev_ring hz'
  have he := Contact.ordered hd g hx hy
  have h₁ := leg_step hm
  have h₂ := leg_step hn
  rcases (show (j = x ∧ z = y ∧ y = x+1) ∨ (j = y ∧ z = x ∧ x = y-1) by omega) with
    ⟨rfl,rfl,he⟩|⟨rfl,rfl,he⟩
  · subst z
    exact ⟨false,k,l,First.of_paths hk hl (by simp [source,neighbor]; omega)
      (by simp [source,neighbor]; omega) g⟩
  · subst z
    exact ⟨true,l,k,First.of_paths hl hk (by simp [source,neighbor]; omega)
      (by simp [source,neighbor]; omega) g⟩

end
end KPZ.Delay
