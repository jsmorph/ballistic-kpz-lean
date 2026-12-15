module

public import KPZ.HeightMoments.Ledger

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response

variable {i x y : ℤ} {r : History} {u v w : List Move} {D : Box} {p : List ℕ}

def Reads (r : History) (x y : ℤ) (p : List ℕ) (w : List Move) : Prop :=
  Path r x w ∧ endpoint x w = y ∧
    ∀ s l : History, r = s++l → ∃ a b, w = a++b ∧ Path s x a ∧
      (score a:ℝ) = earned p s.length

theorem Itinerary.reads (h : Itinerary r x y p) : ∃ w, Reads r x y p w := by
  induction h with
  | nil x =>
    refine ⟨[],.nil _,rfl,?_⟩
    rintro (_|⟨i,s⟩) l h
    · exact ⟨[],[],rfl,.nil _,rfl⟩
    simp at h
  | @skip x y i r p hi hp ih =>
    obtain ⟨w,hw,he,hs⟩ := ih
    refine ⟨w,.skip hi hw,he,?_⟩
    rintro (_|⟨j,s⟩) l h
    · exact ⟨[],w,rfl,.nil _,rfl⟩
    rw [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨a,b,hh,ha,hb⟩ := hs s l h
    exact ⟨a,b,hh,.skip hi ha,by simpa [earned] using hb⟩
  | @act x y r p m hp ih =>
    obtain ⟨w,hw,he,hs⟩ := ih
    refine ⟨m::w,.act m hw,he,?_⟩
    rintro (_|⟨j,s⟩) l h
    · exact ⟨[],m::w,rfl,.nil _,rfl⟩
    rw [List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    obtain ⟨a,b,hh,ha,hb⟩ := hs s l h
    refine ⟨m::a,b,by rw [hh,List.cons_append],.act m ha,?_⟩
    simp [score,hb,earned]

theorem word_inside (h : Path r x w) (hr : ∀ i ∈ r, i ∈ D) (he : endpoint x w ∈ D) :
    inside D x w := by
  induction h with
  | nil => exact he
  | skip _ _ ih => exact ih (fun _ h => hr _ (List.mem_cons_of_mem _ h)) he
  | act _ _ ih => exact ⟨hr _ List.mem_cons_self,
      ih (fun _ h => hr _ (List.mem_cons_of_mem _ h)) he⟩

theorem prefix_unique {a b : List Move} (hu : Path r x u) (hv : Path r x v)
    (he : u++a = v++b) : u = v := by
  induction hu generalizing v with
  | nil => cases hv;rfl
  | skip hn _ ih =>
    cases hv with
    | skip _ hv => exact ih hv he
    | act => exact (hn rfl).elim
  | act m _ ih =>
    cases hv with
    | skip hn _ => exact (hn rfl).elim
    | act l hv =>
      rw [List.cons_append,List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      exact congrArg (List.cons m) (ih hv he)

theorem segment_prefix_unique {ω : Slice} {a b : List Move}
    (hu : Segment ω x u) (hv : Segment ω x v) (he : u++a = v++b) : u = v := by
  obtain ⟨_,h₁,h₂⟩ := (hu.and hv).exists
  exact prefix_unique h₁ h₂ he


variable {t : ℝ≥0} {ξ : Timeline} {E : Box} {q : List ℕ}

theorem Returns.inside (h : Ordered t ξ) (hp : Returns t ξ D p)
    (hw : Reads (ξ (0,t) D) 0 0 p w) : Response.inside D 0 w := by
  refine word_inside hw.1 (fun _ hi => Barrier.in_view (h.consistent _ (cut_end _)) hi) ?_
  rw [hw.2.1]
  exact hp.1

theorem Returns.segment (h : Ordered t ξ) (hp : Returns t ξ D p)
    (hw : Reads (ξ (0,t) D) 0 0 p w) : Segment (ξ (0,t)) 0 w :=
  (hp.inside h hw).segment (h.consistent _ (cut_end _)) hw.1

theorem Returns.observed (h : Ordered t ξ) (hp : Returns t ξ D p)
    (hw : Reads (ξ (0,t) D) 0 0 p w) {a : ℝ} (ha : a ∈ cuts t) :
    ∃ u v, w = u++v ∧ Segment (ξ (0,a)) 0 u ∧ (score u:ℝ) = ledger ξ D p a := by
  obtain ⟨u,v,he,hu,hs⟩ := hw.2.2 _ _ (h.append ha (cut_end _) (cuts_sub _ ha).2 D)
  have hi := hp.inside h hw
  rw [he] at hi
  exact ⟨u,v,he,(word_inside hu (fun _ hy => Barrier.in_view (h.consistent _ ha) hy)
    hi.cut).segment (h.consistent _ ha) hu,hs⟩

theorem Returns.agree (h : Ordered t ξ) (hp : Returns t ξ D p)
    (hw : Reads (ξ (0,t) D) 0 0 p w) (hq : Returns t ξ E q)
    (hw' : Reads (ξ (0,t) E) 0 0 q w) :
    Set.EqOn (ledger ξ D p) (ledger ξ E q) (cuts t) := by
  intro a ha
  obtain ⟨u,v,he,hu,hs⟩ := hp.observed h hw ha
  obtain ⟨u',v',he',hu',hs'⟩ := hq.observed h hw' ha
  rw [← hs,← hs',segment_prefix_unique hu hu' (he.symm.trans he')]

theorem Ordered.finite_words (h : Ordered t ξ) :
    {w | Segment (ξ (0,t)) 0 w}.Finite := by
  obtain ⟨N,hN⟩ := h.finite
  apply (Exposure.finite_paths (ξ (0,t) (window 0 N)) 0).subset
  intro w hw
  have hs : Segment (ξ (0,t)) 0 w := hw
  obtain ⟨B,hB⟩ := hs.exists
  have he := hB.le_depth.trans (hN B)
  exact hs.at_box (h.consistent _ (cut_end _)) (Response.inside.of_length
    (fun z hz => mem_window.mpr ((mem_window.mp hz).trans he)))

end
end KPZ.HeightMoments
