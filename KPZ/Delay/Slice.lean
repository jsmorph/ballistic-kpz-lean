module

public import KPZ.Delay.First

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d j j' : ℤ} {k l k' l' : ℕ} {p q q' r : History} {i i' : Bool}

def Hit (d : ℤ) (i : Bool) (j : ℤ) (p r q : History) : Prop :=
  ∃ a c k l, r = a ++ j::c ∧ First d i j (p ++ a) (c ++ q) k l

def Change (d : ℤ) (p r q : History) : Prop :=
  ¬ Contact d p (r ++ q) ∧ Contact d (p ++ r) q

theorem Hit.change (h : Hit d i j p r q) (hd : 0 < d) : Change d p r q := by
  obtain ⟨a,c,k,l,rfl,h⟩ := h
  constructor
  · intro g
    simp only [List.append_assoc,List.cons_append] at g
    exact h.before hd g.forward
  · have h₁ : Contact d ((p ++ a) ++ [j] ++ c) q := h.after.forward
    simpa using h₁

theorem Change.hit (h : Change d p r q) (hd : 0 < d) : ∃ i j, Hit d i j p r q := by
  induction r generalizing p with
  | nil => simp [Change] at h
  | cons j r ih =>
    obtain ⟨h₁,h₂⟩ := h
    by_cases hg : Contact d (p ++ [j]) (r ++ q)
    · obtain ⟨i,k,l,h⟩ := first_of_contact hd hg h₁
      exact ⟨i,j,[],r,k,l,rfl,by simpa⟩
    obtain ⟨i,j',a,c,k,l,e,h⟩ := ih (p := p ++ [j]) ⟨hg,by simpa⟩
    exact ⟨i,j',j::a,c,k,l,by simp [e],by simpa using h⟩

theorem Hit.mem (h : Hit d i j p r q) : j ∈ r := by
  obtain ⟨a,c,k,l,rfl,h⟩ := h
  simp

theorem First.unique_right (h : First d i j p q k l) (hd : 0 < d)
    (g : First d i' j' (p ++ r) q' k' l') (e : j::q = r ++ j'::q') : j = j' := by
  cases r with
  | nil => exact (List.cons.inj e).1
  | cons z r =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have hh := h.after.forward (q := r)
    exact False.elim (g.before hd (by simpa using hh))

theorem Hit.unique (h : Hit d i j p r q) (hd : 0 < d) (g : Hit d i' j' p r q) :
    j = j' := by
  obtain ⟨a,c,k,l,rfl,h⟩ := h
  obtain ⟨a',c',k',l',e,g⟩ := g
  rcases List.append_eq_append_iff.mp e with ⟨s,rfl,he⟩|⟨s,rfl,he⟩
  · rw [← List.append_assoc] at g
    apply h.unique_right hd g
    simpa using congrArg (· ++ q) he
  · rw [← List.append_assoc] at h
    apply (g.unique_right hd h ?_).symm
    simpa using congrArg (· ++ q) he

end
end KPZ.Delay
