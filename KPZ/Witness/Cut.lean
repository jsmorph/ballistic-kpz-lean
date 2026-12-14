module

public import KPZ.Witness.Grid

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Grid

variable (G : Grid)

def Short (w : List Mark) : Prop :=
  w.length ≤ 2*G.span ∧ ∀ k, |G.shift (w.take k)| ≤ 2*G.s

def Full (w : List Mark) : Prop :=
  w.length = 2*G.span ∨ G.s ≤ |G.shift w|

def Within (z : Label) (a : ℕ) (x : ℤ) (w : List Mark) : Prop :=
  G.tick z ≤ a ∧ a + w.length ≤ G.tick z + 3*G.span ∧
    ∀ u v : List Mark, w = u++v → |G.rel (a+u.length) (x+net u) - G.axis z| ≤ 3*G.s

theorem cut (w : List Mark) :
    G.Short w ∨ ∃ u v, w = u++v ∧ 0 < u.length ∧ G.Short u ∧ G.Full u := by
  classical
  by_cases h : ∃ k, k ≤ w.length ∧ (2*G.span ≤ k ∨ G.s ≤ |G.shift (w.take k)|)
  · right
    obtain ⟨hl,hk⟩ := Nat.find_spec h
    have hp : 0 < Nat.find h := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz] at hk
      have ht := G.span_pos
      simp only [List.take_zero,shift_nil,abs_zero] at hk
      rcases hk with h|h
      · omega
      · exact G.s_pos.not_ge h
    obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [he] at hl hk
    have hmin (j : ℕ) (hj : j ≤ k) :
        j < 2*G.span ∧ |G.shift (w.take j)| < G.s := by
      have := Nat.find_min h (m := j) (by omega)
      push Not at this
      exact this (by omega)
    obtain ⟨ht,hs⟩ := hmin k le_rfl
    have hs' : |G.shift (w.take (k+1))| ≤ 2*G.s := by
      rw [List.take_succ_eq_append_getElem hl,shift_append]
      exact (abs_add_le _ _).trans (by linarith [G.shift_single w[k],G.hs])
    refine ⟨w.take (k+1),w.drop (k+1),(List.take_append_drop _ _).symm,?_,?_,?_⟩
    · rw [List.length_take,min_eq_left hl]
      omega
    · refine ⟨by rw [List.length_take,min_eq_left hl]; omega,?_⟩
      intro j
      rw [List.take_take]
      rcases lt_or_ge j (k+1) with hj|hj
      · rw [min_eq_left hj.le]
        linarith [(hmin j (by omega)).2,G.hs]
      · rw [min_eq_right hj]
        exact hs'
    · unfold Full
      rw [List.length_take,min_eq_left hl]
      exact hk.imp_left (fun h => by omega)
  · left
    push Not at h
    refine ⟨(h _ le_rfl).1.le,fun k => ?_⟩
    have ht := (h (min k w.length) (min_le_right _ _)).2
    rw [← List.take_take,List.take_length] at ht
    linarith [G.hs]

variable {G} {a : ℕ} {x : ℤ} {z : Label} {u w v : List Mark}

theorem Short.bound (h : G.Short w) : |G.shift w| ≤ 2*G.s := by
  simpa using h.2 w.length

theorem Short.left (h : G.Short (u++v)) : |G.shift u| ≤ 2*G.s := by
  simpa using h.2 u.length

theorem Short.middle (h : G.Short (u++w++v)) : |G.shift w| ≤ 4*G.s := by
  have h₁ := h.left
  have h₂ : |G.shift u| ≤ 2*G.s := (List.append_assoc _ _ _ ▸ h : G.Short (u++(w++v))).left
  rw [shift_append] at h₁
  rw [abs_le] at *
  constructor <;> linarith

theorem Short.within (h : G.Short w) (a : ℕ) (x : ℤ) : G.Within (G.idx a x) a x w := by
  obtain ⟨hl,hu⟩ := G.tick_idx a x
  have ht := h.1
  refine ⟨hl,by omega,?_⟩
  intro u v he
  have hs := (he ▸ h : G.Short (u++v)).left
  rw [rel_add]
  obtain ⟨h₁,h₂⟩ := G.axis_idx a x
  rw [abs_le] at hs ⊢
  constructor <;> linarith [G.hs]

theorem Within.middle (h : G.Within z a x (u++w++v)) :
    G.Within z (a+u.length) (x+net u) w := by
  obtain ⟨hl,hu,hs⟩ := h
  simp only [List.length_append] at hu
  refine ⟨by omega,by omega,?_⟩
  intro p q he
  simpa [net_append,add_assoc] using hs (u++p) (q++v) (by rw [he]; simp [List.append_assoc])

theorem Within.start (h : G.Within z a x w) : |G.rel a x - G.axis z| ≤ 3*G.s := by
  simpa using h.2.2 [] w rfl

theorem Within.stop (h : G.Within z a x w) :
    |G.rel (a+w.length) (x+net w) - G.axis z| ≤ 3*G.s :=
  h.2.2 w [] (List.append_nil _).symm

end Grid

end
end KPZ.Witness
