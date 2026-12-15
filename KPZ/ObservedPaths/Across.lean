module

public import KPZ.ObservedPaths.Costs

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open Response.Marks (Tame level)
variable {α β : Slice} {f : ℤ → ℝ} {J : Prices}

def across (α ω β : Slice) := KPZ.join (α,KPZ.join (ω,β))

def fromTarget (x : ℤ) (f : ℤ → ℝ) : Prices :=
  ⟨{x},Finset.singleton_nonempty _,fun _ => 0,f⟩

theorem segment_append (hp : Segment α x p) (hw : Segment ω (endpoint x p) w)
    (hq : Segment β (endpoint (endpoint x p) w) q) :
    Segment (across α ω β) x (p ++ (w ++ q)) := by
  filter_upwards [hp,hw,hq] with B hp hw hq
  exact hp.append (hw.append hq)

theorem segment_split (ha : Consistent α) (ho : Consistent ω) (hb : Consistent β)
    (h : Segment (across α ω β) x u) :
    ∃ p w q, u = p ++ (w ++ q) ∧ Segment α x p ∧ Segment ω (endpoint x p) w ∧
      Segment β (endpoint (endpoint x p) w) q := by
  obtain ⟨B,hi,hp⟩ := ((contains_eventually x u).and h).exists
  change Path (α B ++ (ω B ++ β B)) x u at hp
  obtain ⟨p,v,rfl,hfirst,hv⟩ := hp.split
  obtain ⟨w,q,rfl,hw,hq⟩ := hv.split
  exact ⟨p,w,q,rfl,hi.append.1.segment ha hfirst,
    hi.append.2.append.1.segment ho hw,hi.append.2.append.2.segment hb hq⟩

theorem across_exists (x : ℤ) (f : ℤ → ℝ) (ha : Tame (level α) α)
    (ho : Consistent ω) (hd : ∀ i, FiniteDepth ω i) (hb : Tame (level β) β) :
    ∃ p w q, Wins (fromTarget x f) x (p ++ (w ++ q)) (across α ω β) ∧
      Segment α x p ∧ Segment ω (endpoint x p) w ∧ Segment β (endpoint (endpoint x p) w) q := by
  have hc : Consistent (across α ω β) := Marks.consistent_join (p := (α,KPZ.join (ω,β)))
    ha.consistent (Marks.consistent_join (p := (ω,β)) ho hb.consistent)
  have hd' := Marks.depth_join (p := (α,KPZ.join (ω,β))) ha.finite
    (Marks.depth_join (p := (ω,β)) hd hb.finite)
  obtain ⟨y,u,hu⟩ := wins_exists hc hd' (fromTarget x f)
  obtain rfl : y = x := Finset.mem_singleton.mp hu.optimum.1
  obtain ⟨p,w,q,rfl,hp,hw,hq⟩ :=
    segment_split ha.consistent ho hb.consistent hu.optimum.2.1
  exact ⟨p,w,q,hu,hp,hw,hq⟩

theorem total_fromTarget (f : ℤ → ℝ) (x : ℤ) (p w q : List Move) :
    (fromTarget x f).total x (p ++ (w ++ q)) =
      (score p : ℝ) + ((score w : ℝ) + value f (endpoint (endpoint x p) w) q) := by
  simp [Prices.total,fromTarget,value,score_append,endpoint_append,add_assoc]

theorem trim_left (p : List Move) (h : key (p ++ w) ≤ key (p ++ u)) : key w ≤ key u := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    change -(a.dest 0) :: key (p ++ w) ≤ -(a.dest 0) :: key (p ++ u) at h
    rcases h.eq_or_lt with he|hl
    · exact ih (List.cons.inj he).2.le
    exact ih (((List.cons_lt_cons_iff.mp hl).resolve_left (lt_irrefl _)).2.le)

theorem trim_right (hw : Path r x w) (hu : Path r x u)
    (h : key (w ++ p) ≤ key (u ++ q)) : key w ≤ key u := by
  induction r generalizing x w u with
  | nil => cases hw; cases hu; exact le_rfl
  | cons i r ih =>
    cases hw with
    | skip ha hw =>
      cases hu with
      | skip _ hu => exact ih hw hu h
      | act => contradiction
    | act a hw =>
      cases hu with
      | skip => contradiction
      | act b hu =>
        change -(a.dest 0) :: key (_ ++ p) ≤ -(b.dest 0) :: key (_ ++ q) at h
        rcases h.eq_or_lt with he|hl
        · obtain ⟨he,hk⟩ := List.cons.inj he
          obtain rfl : a = b := move_injective (neg_injective he)
          exact (matching_prefix hw hu (key_injective hk)).1 ▸ le_rfl
        rcases List.cons_lt_cons_iff.mp hl with hl|⟨he,hk⟩
        · exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inl hl))
        obtain rfl : a = b := move_injective (neg_injective he)
        rcases (ih hw hu hk.le).eq_or_lt with he|hu
        · exact le_of_eq (congrArg (List.cons (-(a.dest 0))) he)
        exact le_of_lt (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,hu⟩))

end
end KPZ.ObservedPaths
