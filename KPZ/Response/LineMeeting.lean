module

public import KPZ.Response.LineApart

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

open Exposure

variable {S : Set ℝ} {y : Input} {B : Box} {u v a b p q H : ℝ}
    {x z i j k : ℤ} {w t f g l : List Move} {r s R : History}

private theorem split_filtered (he : restrict B R = r++s) :
    ∃ A C, R = A++C ∧ restrict B A = r ∧ restrict B C = s := by
  induction R generalizing r with
  | nil =>
    have hh : [] = r++s := he
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hh.symm
    exact ⟨[],[],rfl,rfl,rfl⟩
  | cons i R ih =>
    rw [restrict_cons] at he
    split at he
    next hi =>
      cases r with
      | nil => exact ⟨[],i::R,rfl,rfl,by rw [restrict_cons,ite_eq_left hi]; exact he⟩
      | cons j r =>
        rw [List.cons_append,List.cons.injEq] at he
        obtain ⟨rfl,hh⟩ := he
        obtain ⟨A,C,rfl,h₁,h₂⟩ := ih hh
        exact ⟨i::A,C,rfl,by rw [restrict_cons,ite_eq_left hi,h₁],h₂⟩
    next hi =>
      obtain ⟨A,C,rfl,h₁,h₂⟩ := ih he
      exact ⟨i::A,C,rfl,by rw [restrict_cons,ite_eq_right hi,h₁],h₂⟩

theorem expand_meets (h : Meets x w z t (restrict B R)) (hw : inside B x w)
    (ht : inside B z t) : Meets x w z t R := by
  obtain ⟨r,s,a,b,c,d,i,hr,rfl,rfl,ha,hc,he,hf,hb,hd⟩ := h
  obtain ⟨A,C,rfl,rfl,rfl⟩ := split_filtered hr
  obtain ⟨ha',hb'⟩ := hw.append
  obtain ⟨hc',hd'⟩ := ht.append
  rw [he] at hb'
  rw [hf] at hd'
  exact ⟨A,C,a,b,c,d,i,rfl,rfl,rfl,ha'.expand ha,hc'.expand hc,he,hf,
    hb'.expand hb,hd'.expand hd⟩

theorem Apart.box {ω : Slice} (h : Apart ω x w z t) (hc : Consistent ω)
    (hw : inside B x w) (ht : inside B z t) : ¬ Meets x w z t (ω B) := by
  obtain ⟨A,hA,hn⟩ := ((eventually_ge_atTop B).and h).exists
  intro he
  apply hn
  rw [← hc _ _ hA] at he
  exact expand_meets he hw ht

def Part (y : Input) (u a b v : ℝ) (x : ℤ) (w : List Move) (i : ℤ) (f : List Move) :=
  ∃ r s, w = r++f++s ∧ Segment (read y u a) x r ∧ endpoint x r = i ∧
    Segment (read y a b) i f ∧ Segment (read y b v) (endpoint i f) s

theorem Part.confined (h : Part y u a b v x w i f) (hw : inside B x w) : inside B i f := by
  obtain ⟨_,_,rfl,_,rfl,_⟩ := h
  exact hw.append.1.append.2

theorem Part.middle (h : Part y u a b v x w i f) :
    Segment (read y a b) i f := by
  obtain ⟨_,_,_,_,_,h',_⟩ := h
  exact h'

theorem Part.apart (h : Part y u a b v x w i f) (h' : Part y u a b v z t j g)
    (hm : Sound S y) (hu : u ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hv : v ∈ S)
    (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hn : Apart (read y u v) x w z t) : Apart (read y a b) i f j g := by
  obtain ⟨r,s,rfl,hr,rfl,_,hs⟩ := h
  obtain ⟨r',s',rfl,hr',rfl,_,hs'⟩ := h'
  have hl := hn.left hm hu hb hv (hua.trans hab) hbv
    (by rwa [endpoint_append]) (by rwa [endpoint_append])
  exact hl.right hm hu ha hb hua hab hr hr'

theorem Part.focus (h : Part y u a b v x w i f) (hi : inside B i f)
    (ht : Through y B a p q b i f k l)
    (hm : Sound S y) (hu : u ∈ S) (ha : a ∈ S) (hp : p ∈ S)
    (hq : q ∈ S) (hb : b ∈ S) (hv : v ∈ S)
    (hua : u ≤ a) (hap : a ≤ p) (hqb : q ≤ b) (hbv : b ≤ v) :
    Part y u p q v x w k l ∧ inside B k l := by
  obtain ⟨r,s,rfl,hr,rfl,_,hs⟩ := h
  obtain ⟨m,n,rfl,h₁,rfl,h₂,h₃⟩ := ht
  obtain ⟨h₄,h₅⟩ := hi.append
  obtain ⟨h₆,h₇⟩ := h₄.append
  simp only [endpoint_append] at h₅ hs
  refine ⟨⟨r++m,n++s,by simp,
    hm.concat hu ha hp hua hap hr (h₆.segment (hm.reg.consistent _ _) h₁),endpoint_append ..,
    h₇.segment (hm.reg.consistent _ _) h₂,
    hm.concat hq hb hv hqb hbv (h₅.segment (hm.reg.consistent _ _) h₃) hs⟩,h₇⟩

def Crosses (S : Set ℝ) (y : Input) (u v : ℝ) (B : Box) (H : ℝ) (x : ℤ) (w : List Move) :=
  ∃ a ∈ S, ∃ b ∈ S, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
    ∃ i f, Part y u a b v x w i f ∧ inside B i f ∧ H ≤ earned a b f

theorem Crosses.meeting (h : Crosses S y u v B H x w) (h' : Crosses S y u v B H z t)
    (hm : Sound S y) (hu : u ∈ S) (hv : v ∈ S) (hc : common u v B H y) :
    ¬ Apart (read y u v) x w z t := by
  intro hn
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃,i,f,hp,hi,he⟩ := h
  obtain ⟨c,hc',d,hd,h₄,h₅,h₆,j,g,hp',hj,hf⟩ := h'
  obtain ⟨h₇,_,_,_,_,hg,hg',hs⟩ := hc.paths hm.reg hm.mesh (Finset.Subset.refl _)
    ha hb hc' hd h₁ h₂ h₃ h₄ h₅ h₆ hi.start hi.endpoint_mem he hj.start hj.endpoint_mem hf
    (hp.middle.at_box (hm.reg.consistent _ _) hi)
    (hp'.middle.at_box (hm.reg.consistent _ _) hj)
  have hr : max a c ∈ S :=
    (max_choice a c).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc')
  have hq : min b d ∈ S :=
    (min_choice b d).elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ hd)
  obtain ⟨h₈,h₉⟩ := hp.focus hi hg hm hu ha hr hq hb hv h₁ (le_max_left _ _)
    (min_le_left _ _) h₃
  obtain ⟨h₁₀,h₁₁⟩ := hp'.focus hj hg' hm hu hc' hr hq hd hv h₄ (le_max_right _ _)
    (min_le_right _ _) h₆
  exact (h₈.apart h₁₀ hm hu hr hq hv (h₁.trans (le_max_left _ _)) h₇.le
    ((min_le_right _ _).trans h₆) hn).box (hm.reg.consistent _ _) h₉ h₁₁ hs.meets

end Coarse

end Coordinates

end Response

end
end KPZ
