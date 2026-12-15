module

public import KPZ.Delay.Leaders

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d a x y z j : ℤ} {k l m n : ℕ} {p q r : History}

theorem best_continue (h : Leg p x y k) (q : History) : k + best q y ≤ best (p ++ q) x := by
  obtain ⟨_,g⟩ := leg_best q y
  exact leg_bound (h.append g)

def Through (a : ℤ) (p q : History) (x : ℤ) : Prop :=
  ∃ k, Leg p a x k ∧ best (p ++ q) a = k + best q x

theorem through_exists (p q : History) (a : ℤ) : ∃ x, Through a p q x := by
  obtain ⟨z,h⟩ := leg_best (p ++ q) a
  rw [Reversal.leg_append] at h
  obtain ⟨x,u,v,hu,hv,he⟩ := h
  exact ⟨x,u,hu,le_antisymm (he.trans (Nat.add_le_add_left (leg_bound hv) _))
    (best_continue hu q)⟩

theorem Through.forward (h : Through a p (q ++ r) x) (g : Through x q r y) :
    Through a (p ++ q) r y := by
  obtain ⟨k,hk,ek⟩ := h
  obtain ⟨l,hl,el⟩ := g
  exact ⟨k+l,hk.append hl,by rw [List.append_assoc,ek,el,add_assoc]⟩

theorem Through.cross (h : Through a p q y) (g : Through d p q x) (had : a ≤ d) (hxy : x ≤ y) :
    Through a p q x ∧ Through d p q y := by
  obtain ⟨k,hk,ek⟩ := h
  obtain ⟨l,hl,el⟩ := g
  obtain ⟨m,n,hm,hn,he⟩ := Fields.exchange had hxy hk hl
  have h₁ := best_continue hm q
  have h₂ := best_continue hn q
  exact ⟨⟨m,hm,by omega⟩,n,hn,by omega⟩

def Contact (d : ℤ) (p q : History) := ∃ x, Through 0 p q x ∧ Through d p q x

theorem Contact.forward (h : Contact d p (q ++ r)) : Contact d (p ++ q) r := by
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨y,hy⟩ := through_exists q r x
  exact ⟨y,hx.forward hy,hx'.forward hy⟩

theorem Contact.ordered (hd : 0 < d) (h : ¬ Contact d p q)
    (hx : Through 0 p q x) (hy : Through d p q y) : x < y := by
  by_contra! e
  exact h ⟨x,hx,(hx.cross hy hd.le e).2⟩

theorem Contact.start (hd : 0 < d) (r : History) : ¬ Contact d [] r := by
  rintro ⟨x,⟨_,⟨_,h,e,_⟩,_⟩,⟨_,⟨_,g,f,_⟩,_⟩⟩
  cases h
  cases g
  simp only [endpoint] at e f
  omega

theorem prev_ring (h : Through a (p ++ [j]) q y) :
    ∃ x k l, Through a p (j :: q) x ∧ Leg p a x k ∧ Leg [j] x y l ∧
      best (p ++ j :: q) a = k + l + best q y := by
  obtain ⟨m,hm,he⟩ := h
  rw [Reversal.leg_append] at hm
  obtain ⟨x,k,l,hk,hl,hm⟩ := hm
  have h₁ := best_continue hk (j::q)
  have h₂ : l + best q y ≤ best (j::q) x := best_continue hl q
  rw [List.append_assoc,List.singleton_append] at he
  exact ⟨x,k,l,⟨k,hk,by omega⟩,hk,hl,by omega⟩

theorem through_jump (h : Leg p a x k)
    (hy : y = x-1 ∨ y = x+1) (he : best (p ++ x::q) a = k + best q y) :
    Through a p (x::q) x ∧ Through a (p ++ [x]) q y := by
  have hs : Leg [x] x y 0 := (Reversal.step_iff _ _ _).mpr (by omega)
  have h₁ := best_continue h (x::q)
  have h₂ : 0 + best q y ≤ best (x::q) x := best_continue hs _
  exact ⟨⟨k,h,by omega⟩,k+0,h.append hs,by simpa⟩

theorem through_wait (h : Leg p a y k)
    (he : best (p ++ j::q) a = k + best q y) :
    Through a p (j::q) y ∧ Through a (p ++ [j]) q y := by
  have h₁ := best_continue h (j::q)
  have h₂ : 0 + best q y ≤ best (j::q) y := best_continue (Leg.wait [j] y) _
  exact ⟨⟨k,h,by omega⟩,k+0,h.append (Leg.wait _ _),by simpa⟩

end
end KPZ.Delay
