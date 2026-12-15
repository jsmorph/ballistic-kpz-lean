module

public import KPZ.Response.LineCuts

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

variable {x z i : ℤ} {w t f g a c : List Move} {r s p : History} {D : Box}

theorem inside_join (hf : inside D x f) (hg : inside D (endpoint x f) g) :
    inside D x (f++g) := by
  refine inside.of_visits fun _ hv => ?_
  exact hv.append.elim (fun h => h.mem hf) (fun h => h.mem hg)

private theorem detached (hx : x ≠ z) (ha : Path [i] x a) (hc : Path [i] z c)
    (h : ¬ Meets (endpoint x a) w (endpoint z c) t r) :
    ¬ Meets x (a++w) z (c++t) (i::r) := by
  rintro ⟨_|⟨j,p⟩,s,e,f,g,k,l,hs,he,hg,h₁,h₂,h₃,h₄,h₅,h₆⟩
  · cases h₁
    cases h₂
    exact hx (h₃.trans h₄.symm)
  rw [List.cons_append,List.cons.injEq] at hs
  obtain ⟨rfl,rfl⟩ := hs
  obtain ⟨b,d,rfl,hb,hd⟩ := (show Path ([i]++p) x e from h₁).split
  obtain ⟨m,n,rfl,hm,hn⟩ := (show Path ([i]++p) z g from h₂).split
  rw [List.append_assoc] at he hg
  obtain ⟨rfl,rfl⟩ := matching_prefix ha hb he
  obtain ⟨rfl,rfl⟩ := matching_prefix hc hm hg
  rw [endpoint_append] at h₃ h₄
  exact h ⟨p,s,d,f,n,k,l,rfl,rfl,rfl,hd,hn,h₃,h₄,h₅,h₆⟩

structure Lift (x : ℤ) (w f : List Move) : Prop where
  endpoint_eq : endpoint x f = endpoint x w
  gain : score w ≤ score f
  confines : ∀ D, inside D x w → inside D x f

theorem Lift.refl (x : ℤ) (w : List Move) : Lift x w w :=
  ⟨rfl,le_rfl,fun _ h => h⟩

theorem Lift.prepend (h : Lift (endpoint x a) w f) : Lift x (a++w) (a++f) := by
  refine ⟨by rw [endpoint_append,endpoint_append,h.endpoint_eq],?_,?_⟩
  · rw [score_append,score_append]
    exact Nat.add_le_add_left h.gain _
  exact fun _ hi => inside_join hi.append.1 (h.confines _ hi.append.2)

theorem Lift.add_stay (h : Lift x w f) (he : endpoint x a = x)
    (hi : ∀ D, x ∈ D → inside D x a) : Lift x w (a++f) := by
  refine ⟨by rw [endpoint_append,he,h.endpoint_eq],?_,?_⟩
  · rw [score_append]
    exact h.gain.trans (Nat.le_add_left _ _)
  exact fun D hw => inside_join (hi D hw.start) (by rw [he]; exact h.confines D hw)

private theorem at_letter (i x : ℤ) :
    ∃ a, Path [i] x a ∧ endpoint x a = x ∧ ∀ D, x ∈ D → inside D x a := by
  by_cases h : i = x
  · subst i
    exact ⟨[.stay],.act _ (.nil _),rfl,fun _ h => ⟨h,h⟩⟩
  exact ⟨[],.skip h (.nil _),rfl,fun _ h => h⟩

theorem insert_pair (hw : Path r x w) (ht : Path r z t) (h : ¬ Meets x w z t r)
    (hr : r.Sublist s) :
    ∃ f g, Path s x f ∧ Path s z g ∧ ¬ Meets x f z g s ∧ Lift x w f ∧ Lift z t g := by
  induction hr generalizing x z w t with
  | slnil => exact ⟨w,t,hw,ht,h,.refl _ _,.refl _ _⟩
  | cons i _ ih =>
    have hx : x ≠ z := by rintro rfl; exact h (.start hw ht)
    obtain ⟨f,g,hf,hg,hn,h₁,h₂⟩ := ih hw ht h
    obtain ⟨a,ha,he,hp⟩ := at_letter i x
    obtain ⟨c,hc,he',hp'⟩ := at_letter i z
    exact ⟨a++f,c++g,ha.append (by rwa [he]),hc.append (by rwa [he']),
      detached hx ha hc (by rwa [he,he']),h₁.add_stay he hp,h₂.add_stay he' hp'⟩
  | @cons_cons r s i _ ih =>
    have hx : x ≠ z := by rintro rfl; exact h (.start hw ht)
    obtain ⟨a,b,rfl,ha,hb⟩ := (show Path ([i]++r) x w from hw).split
    obtain ⟨c,d,rfl,hc,hd⟩ := (show Path ([i]++r) z t from ht).split
    obtain ⟨f,g,hf,hg,hn,h₁,h₂⟩ := ih hb hd (fun h' => h (h'.prepend ha hc))
    exact ⟨_,_,ha.append hf,hc.append hg,detached hx ha hc hn,h₁.prepend,h₂.prepend⟩

theorem lift_single (hw : Path r x w) (hr : r.Sublist s) :
    ∃ f, Path s x f ∧ Lift x w f := by
  induction hr generalizing x w with
  | slnil => exact ⟨w,hw,.refl _ _⟩
  | cons i _ ih =>
    obtain ⟨f,hf,hl⟩ := ih hw
    obtain ⟨a,ha,he,hp⟩ := at_letter i x
    exact ⟨a++f,ha.append (by rwa [he]),hl.add_stay he hp⟩
  | @cons_cons r s i _ ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := (show Path ([i]++r) x w from hw).split
    obtain ⟨f,hf,hl⟩ := ih hb
    exact ⟨_,ha.append hf,hl.prepend⟩

theorem restrict_meets (h : Meets x w z t r) (hw : inside D x w) (ht : inside D z t) :
    Meets x w z t (restrict D r) := by
  obtain ⟨p,s,a,b,c,d,i,rfl,rfl,rfl,ha,hc,he,hf,hb,hd⟩ := h
  obtain ⟨ha',hb'⟩ := hw.append
  obtain ⟨hc',hd'⟩ := ht.append
  rw [he] at hb'
  rw [hf] at hd'
  exact ⟨_,_,a,b,c,d,i,List.filter_append ..,rfl,rfl,ha'.restrict ha,hc'.restrict hc,he,hf,
    hb'.restrict hb,hd'.restrict hd⟩

end Coarse

end Coordinates

end Response

end
end KPZ
