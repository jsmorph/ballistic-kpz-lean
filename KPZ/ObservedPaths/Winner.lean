module

public import KPZ.Response.InteriorCuts
public import KPZ.Response.Segment

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

/-- After conditioning on the exterior, each reachable entry site carries
its optimal prefix payoff, and the exit payoff includes the remaining clocks. -/
structure Prices where
  starts : Box
  nonempty : starts.Nonempty
  entry : ℤ → ℝ
  exit : ℤ → ℝ

def value (f : ℤ → ℝ) (x : ℤ) (w : List Move) := (score w:ℝ) + f (endpoint x w)

def Prices.total (J : Prices) (x : ℤ) (w : List Move) :=
  J.entry x + value J.exit x w

def key (w : List Move) := w.map (fun m => -(m.dest 0))

def rank (J : Prices) (x : ℤ) (w : List Move) : ℝ ×ₗ ℤ ×ₗ List ℤ :=
  toLex (J.total x w,toLex (-x,key w))

def Maximal (J : Prices) (x : ℤ) (w : List Move) (r : History) :=
  x ∈ J.starts ∧ Path r x w ∧
    ∀ y ∈ J.starts, ∀ u, Path r y u → J.total y u ≤ J.total x w

def Winner (J : Prices) (x : ℤ) (w : List Move) (r : History) :=
  x ∈ J.starts ∧ Path r x w ∧
    ∀ y ∈ J.starts, ∀ u, Path r y u → rank J y u ≤ rank J x w

variable {J : Prices}

theorem rank_order :
    rank J y u ≤ rank J x w ↔ J.total y u < J.total x w ∨
      J.total y u = J.total x w ∧ (x < y ∨ x = y ∧ key u ≤ key w) := by
  simp [rank,Prod.Lex.le_iff,eq_comm]

theorem key_injective : Function.Injective key := by
  have he : Function.Injective (fun m : Move => -(m.dest 0)) :=
    fun _ _ h => move_injective (neg_injective h)
  exact he.list_map

theorem rank_unique (h : rank J x w = rank J y u) : x = y ∧ w = u := by
  have h₁ := congrArg (fun p => (ofLex (ofLex p).2).1) h
  have h₂ := congrArg (fun p => (ofLex (ofLex p).2).2) h
  exact ⟨neg_injective h₁,key_injective h₂⟩

theorem Winner.maximal (h : Winner J x w r) : Maximal J x w r := by
  refine ⟨h.1,h.2.1,fun y hy u hu => ?_⟩
  exact (rank_order.mp (h.2.2 y hy u hu)).elim LT.lt.le fun he => he.1.le

theorem Winner.unique (h : Winner J x w r) (g : Winner J y u r) : x = y ∧ w = u :=
  rank_unique (le_antisymm (g.2.2 x h.1 w h.2.1) (h.2.2 y g.1 u g.2.1))

theorem Winner.delete (h : Winner J x w s) (hr : Retained x w r s) :
    Winner J x w r := by
  refine ⟨h.1,hr.paths.1,fun y hy u hu => ?_⟩
  rcases preserve_or_gain hu hr.sublist with hf|⟨v,hv,he,hg⟩
  · exact h.2.2 _ hy _ hf
  apply le_trans _ (h.2.2 _ hy _ hv)
  exact rank_order.mpr (Or.inl (by simp [Prices.total,value,he,hg]))

theorem winner_exists (J : Prices) (r : History) : ∃ x w, Winner J x w r := by
  let F := {p : ℤ × List Move | p.1 ∈ J.starts ∧ Path r p.1 p.2}
  have hF : F.Finite := by
    refine (J.starts.finite_toSet.biUnion (fun i _ =>
      (finite_paths r i).image (Prod.mk i))).subset ?_
    rintro ⟨i,w⟩ ⟨hi,hw⟩
    exact Set.mem_biUnion hi ⟨w,hw,rfl⟩
  obtain ⟨z,hz⟩ := J.nonempty
  obtain ⟨v,hv,_⟩ := best_attained r z
  obtain ⟨⟨x,w⟩,hw,hm⟩ := hF.toFinset.exists_max_image (Function.uncurry (rank J))
    ⟨(z,v),hF.mem_toFinset.mpr ⟨hz,hv⟩⟩
  obtain ⟨hx,hp⟩ := hF.mem_toFinset.mp hw
  exact ⟨x,w,hx,hp,fun y hy u hu => hm (y,u) (hF.mem_toFinset.mpr ⟨hy,hu⟩)⟩

end
end KPZ.ObservedPaths
