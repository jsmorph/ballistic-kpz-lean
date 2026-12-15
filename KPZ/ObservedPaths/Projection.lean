module

public import KPZ.ObservedPaths.Transit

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

theorem Transit.first_key (h : Transit x f α ω β p w q)
    (ha : Tame (level α) α) (hb : Tame (level β) β)
    (hu : Segment ω (endpoint x p) u)
    (ht : (prices x α β f).total (endpoint x p) u = (prices x α β f).total (endpoint x p) w) :
    key u ≤ key w := by
  obtain ⟨v,hv,he⟩ := exit_exists (α := α) (x := x) (f := f) hb (endpoint (endpoint x p) u)
  obtain ⟨B,hw,h₀,h₁,h₂⟩ := (h.selected.and (Filter.Eventually.and h.middle
    (Filter.Eventually.and hu (segment_append h.left hu hv)))).exists
  have ht' : (fromTarget x f).total x (p ++ (u ++ v)) =
      (fromTarget x f).total x (p ++ (w ++ q)) := by
    rw [h.total ha hb,total_fromTarget,← (h.paid ha hb).1,← he]
    exact ht
  have hl := rank_order.mp (hw.2.2 x hw.1 _ h₂)
  have hk := ((hl.resolve_left ht'.not_lt).2.resolve_left (lt_irrefl _)).2
  exact trim_right h₁ h₀ (trim_left p hk)

/-- The restriction of the global leftmost optimizer to the middle interval
wins for the entry and exit payoffs computed from the two outside words. -/
theorem Transit.wins (h : Transit x f α ω β p w q)
    (ha : Tame (level α) α) (hb : Tame (level β) β)
    (ho : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    Wins (prices x α β f) (endpoint x p) w ω := by
  filter_upwards [stable ho hd (prices x α β f),h.middle] with B hs hw
  refine ⟨starts_mem ha h.left,hw,?_⟩
  intro y hy u hu
  have hu' := (hs y hy u).mpr hu
  apply rank_order.mpr
  rcases (h.dominates ha hb hy hu').eq_or_lt with he|hl
  · right
    refine ⟨he,?_⟩
    rcases (h.earliest ha hb hy hu' he).eq_or_lt with rfl|hl
    · exact Or.inr ⟨rfl,h.first_key ha hb hu' he⟩
    exact Or.inl hl
  exact Or.inl hl

theorem restriction_exists (x : ℤ) (f : ℤ → ℝ) (ha : Tame (level α) α)
    (ho : Consistent ω) (hd : ∀ i, FiniteDepth ω i) (hb : Tame (level β) β) :
    ∃ p w q, Transit x f α ω β p w q ∧ Wins (prices x α β f) (endpoint x p) w ω := by
  obtain ⟨p,w,q,hw,hp,hu,hq⟩ := across_exists x f ha ho hd hb
  have ht : Transit x f α ω β p w q := ⟨hp,hu,hq,hw⟩
  exact ⟨p,w,q,ht,ht.wins ha hb ho hd⟩

end
end KPZ.ObservedPaths
