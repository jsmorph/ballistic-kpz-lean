module

public import KPZ.PressureBlocks.Cut
public import KPZ.Strip

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness
open scoped Witness

variable {r t p q u v : Rows} {a b : History} {x y z : ℤ} {k : ℕ}

theorem Cut.append_right (h : Cut r p q) (t : Rows) :
    Cut (r++t) (p++blanks t.length) (q++t) := by
  induction h with
  | nil =>
    induction t with
    | nil => exact .nil
    | cons x t _ => exact .here [] x t
  | here a b r =>
    simp only [List.cons_append]
    have he : blanks r.length ++ blanks t.length = blanks (r++t).length := by
      rw [List.length_append,blanks,blanks,blanks,List.replicate_add]
    rw [he]
    exact .here a b _
  | later x _ ih => exact .later x ih

theorem Cut.append_left (h : Cut r p q) (t : Rows) :
    Cut (t++r) (t++p) (blanks t.length++q) := by
  induction t with
  | nil => exact h
  | cons x t ih => exact .later x ih

theorem rows_split (h : Subrows (p++q) t) :
    ∃ u v, t=u++v ∧ Subrows p u ∧ Subrows q v := by
  induction p generalizing t with
  | nil => exact ⟨[],t,rfl,.nil,h⟩
  | cons x p ih =>
    cases h with
    | cons h ht =>
      obtain ⟨u,v,rfl,hu,hv⟩ := ih ht
      exact ⟨_::u,v,rfl,.cons h hu,hv⟩

theorem rows_infix (h : Subrows r t) (hu : u <:+: r) :
    ∃ v, v <:+: t ∧ Subrows u v := by
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨p,q,rfl,hp,_⟩ := rows_split h
  obtain ⟨x,y,rfl,_,hy⟩ := rows_split hp
  exact ⟨y,List.infix_append _ _ _,hy⟩

theorem rows_flatten (h : Subrows r t) : r.flatten.Sublist t.flatten := by
  induction h with
  | nil => exact List.Sublist.refl _
  | cons h _ ih => exact h.append ih

theorem cut_flatten (h : r.flatten = a++b) :
    ∃ p q u v : Rows, Cut r p q ∧ u <+: p ∧ v <:+ q ∧
      u.flatten = a ∧ v.flatten = b ∧ u.length+v.length ≤ r.length+1 := by
  induction r generalizing a with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp (Eq.symm h)
    exact ⟨[],[],[],[],.nil,⟨[],rfl⟩,⟨[],rfl⟩,rfl,rfl,by simp⟩
  | cons x r ih =>
    rw [List.flatten_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨c,rfl,ht⟩|⟨c,rfl,rfl⟩
    · obtain ⟨p,q,u,v,hc,⟨e,rfl⟩,hv,hu,he,hl⟩ := ih ht
      refine ⟨_,_,x::u,v,.later x hc,?_,?_,?_,he,by simp only [List.length_cons];omega⟩
      · exact ⟨e,rfl⟩
      · obtain ⟨a,rfl⟩ := hv
        exact ⟨[]::a,rfl⟩
      · rw [List.flatten_cons,hu]
    exact ⟨_,_,[a],c::r,.here a c r,⟨_,rfl⟩,⟨[],rfl⟩,
      by simp,rfl,by simp [add_comm]⟩

def Intervenes (x z y : ℤ) := x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x

theorem intervening_site (x z : ℤ) (w : List Move) (h : Intervenes x z (endpoint x w)) :
    ∃ u v : List Move, w = u++v ∧ endpoint x u = z := by
  induction w generalizing x with
  | nil =>
    rw [Intervenes,endpoint] at h
    exact ⟨[],[],rfl,by rw [endpoint]; omega⟩
  | cons m w ih =>
    by_cases hx : x = z
    · exact ⟨[],_,rfl,hx⟩
    obtain ⟨u,v,rfl,he⟩ := ih (m.dest x) (by
      rw [Intervenes,endpoint] at h
      rw [Intervenes]
      cases m <;> simp only [Move.dest] at * <;> omega)
    exact ⟨m::u,v,rfl,he⟩

theorem cut_leg (h : Leg r.flatten x y k) (hz : Intervenes x z y) :
    ∃ (p q u v : Rows) (m l : ℕ), Cut r p q ∧ u <+: p ∧ v <:+ q ∧
      Leg u.flatten x z m ∧ Leg v.flatten z y l ∧
      u.length+v.length ≤ r.length+1 ∧ k ≤ m+l := by
  obtain ⟨w,hp,rfl,hs⟩ := h
  obtain ⟨a,b,rfl,rfl⟩ := intervening_site _ _ _ hz
  obtain ⟨c,d,hr,hc,hd⟩ := hp.split_moves
  obtain ⟨p,q,u,v,hcut,hu,hv,he,he',hl⟩ := cut_flatten hr
  rw [score_append] at hs
  rw [endpoint_append]
  exact ⟨p,q,u,v,_,_,hcut,hu,hv,⟨a,he.symm ▸ hc,rfl,le_rfl⟩,⟨b,he'.symm ▸ hd,rfl,le_rfl⟩,
    hl,hs⟩

def Visit (r : Rows) (S U : Set ℤ) (m k : ℕ) :=
  ∃ t, t <:+: r ∧ t.length = m ∧ ∃ x ∈ S, ∃ y ∈ U, Leg t.flatten x y k

variable {S U : Set ℤ} {m : ℕ}

theorem Visit.mono (h : Visit r S U m k) (hr : Subrows r t) : Visit t S U m k := by
  obtain ⟨u,hu,rfl,x,hx,y,hy,hl⟩ := h
  obtain ⟨v,hv,h⟩ := rows_infix hr hu
  exact ⟨v,hv,h.length_eq.symm,x,hx,y,hy,hl.mono (rows_flatten h)⟩

theorem Visit.intermediate (h : Visit r S U m k) (hz : ∀ x ∈ S, ∀ y ∈ U, Intervenes x z y) :
    ∃ (p q : Rows) (i j a b : ℕ), Cut r p q ∧ Visit p S {z} i a ∧ Visit q {z} U j b ∧
      i+j ≤ m+1 ∧ k ≤ a+b := by
  obtain ⟨t,⟨l,s,rfl⟩,rfl,x,hx,y,hy,hl⟩ := h
  obtain ⟨p,q,u,v,a,b,hc,⟨e,rfl⟩,⟨d,rfl⟩,hu,hv,ht,hg⟩ := cut_leg hl (hz x hx y hy)
  refine ⟨_,_,_,_,_,_,(hc.append_left l).append_right s,⟨u,?_,rfl,x,hx,z,rfl,hu⟩,
    ⟨v,?_,rfl,z,rfl,y,hy,hv⟩,ht,hg⟩
  · exact ⟨l,e++blanks s.length,by simp [List.append_assoc]⟩
  exact ⟨blanks l.length++d,s,by simp [List.append_assoc]⟩

end
end KPZ.PressureBlocks
