module

public import KPZ.Penalty.Graph

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Vertex

variable {Λ n : ℕ} {z : Environment} {j x y x' y' : ℤ} {r s : ℝ} {p q : List Vertex}

theorem word_walk (Λ : ℕ) (z : Environment) (j x : ℤ) (u : Word n) :
    ∃ p, Walk Λ z (.site j x) (.site (j+n) (x+offset u)) (reward Λ (window z j n) x u) p := by
  induction n generalizing j x with
  | zero => exact ⟨[],by simpa using Walk.nil (Λ := Λ) (z := z) (.site j x)⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := move_step Λ z j x (u 0)
    obtain ⟨_,w⟩ := ih (j+1) ((u 0).dest x) (Fin.tail u)
    rw [offset_succ,← add_assoc,← dest_zero,reward_succ,window_tail,
      show window z j (n+1) 0 = z j by simp [window],
      show j+↑(n+1) = j+1+n by omega]
    exact ⟨_,h.prepend w⟩

theorem Walk.dominated (w : Walk Λ z (.site j x) (.site (j+n) y) r p) :
    ∃ u : Word n, x+offset u = y ∧ r ≤ reward Λ (window z j n) x u := by
  induction n generalizing j x r p with
  | zero =>
    obtain ⟨he,rfl,_⟩ := w.same_time (by simp [Vertex.height])
    exact ⟨Fin.elim0,by simpa using he,le_rfl⟩
  | succ n ih =>
    obtain ⟨b,_,_,_,_,_,rfl,h,w'⟩ := w.head (by omega)
    obtain ⟨a,ha,hr⟩ := h.dominated
    rw [show j+↑(n+1) = j+1+n by omega] at w'
    obtain ⟨u,hu,ht⟩ := ih w'
    refine ⟨Fin.cons a u,?_,?_⟩
    · rw [offset_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero,ha,hu]
    · rw [reward_succ,Fin.cons_zero,Fin.tail_cons,window_tail,ha,
        show window z j (n+1) 0 = z j by simp [window]]
      exact add_le_add hr ht

theorem Walk.le_gain (w : Walk Λ z (.site j x) (.site (j+n) y) r p) :
    r ≤ gain Λ (window z j n) x y := by
  obtain ⟨_,hu,hr⟩ := w.dominated
  exact hr.trans (reward_le_gain Λ _ hu)

theorem optimal_walk (Λ : ℕ) (z : Environment) (j : ℤ) (h : (y-x).natAbs ≤ n) :
    ∃ p, Walk Λ z (.site j x) (.site (j+n) y) (gain Λ (window z j n) x y) p := by
  obtain ⟨u,hu,hr⟩ := gain_attained Λ (window z j n) h
  rw [← hr,← hu]
  exact word_walk Λ z j x u

theorem Step.intersect (h : Step Λ z j x y r p) (h' : Step Λ z j x' y' s q)
    (hx : x < x') (hy : y' < y) : mid j x ∈ p ∧ mid j x ∈ q := by
  cases h <;> cases h' <;> simp <;> omega

theorem Walk.intersect (w : Walk Λ z (.site j x) (.site (j+n) y) r p)
    (w' : Walk Λ z (.site j x') (.site (j+n) y') s q) (hx : x ≤ x') (hy : y' ≤ y) :
    ∃ e, e ∈ site j x::p ∧ e ∈ site j x'::q := by
  induction n generalizing j x x' r s p q with
  | zero =>
    have he : x = y := by simpa using (w.same_time (by simp [Vertex.height])).1
    have he' : x' = y' := by simpa using (w'.same_time (by simp [Vertex.height])).1
    exact ⟨site j x,by simp,by simp [show x = x' by omega]⟩
  | succ n ih =>
    rcases hx.eq_or_lt with rfl|hx
    · exact ⟨site j x,by simp,by simp⟩
    obtain ⟨u,p₁,p₂,_,_,rfl,_,h,t⟩ := w.head (by omega)
    obtain ⟨u',q₁,q₂,_,_,rfl,_,h',t'⟩ := w'.head (by omega)
    rcases le_or_gt u u' with hu|hu
    · rw [show j+↑(n+1) = j+1+n by omega] at t t'
      obtain ⟨e,he,he'⟩ := ih t t' hu
      exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_right _ he),
        List.mem_cons_of_mem _ (List.mem_append_right _ he')⟩
    obtain ⟨he,he'⟩ := h.intersect h' hx hu
    exact ⟨mid j x,List.mem_cons_of_mem _ (List.mem_append_left _ he),
      List.mem_cons_of_mem _ (List.mem_append_left _ he')⟩

theorem gain_monge (Λ : ℕ) (a : Block n) (hx : x ≤ x') (hy : y' ≤ y)
    (h : (y-x).natAbs ≤ n) (h' : (y'-x').natAbs ≤ n) :
    gain Λ a x y + gain Λ a x' y' ≤ gain Λ a x y' + gain Λ a x' y := by
  obtain ⟨_,w⟩ := optimal_walk Λ (extend a) 0 h
  obtain ⟨_,w'⟩ := optimal_walk Λ (extend a) 0 h'
  obtain ⟨_,hp,hq⟩ := w.intersect w' hx hy
  obtain ⟨_,_,_,_,he,t,t'⟩ := w.exchange w' hp hq
  simpa only [window_extend] using he.le.trans (add_le_add t.le_gain t'.le_gain)

end
end KPZ.Penalty
