module

public import KPZ.Response.GapBound

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Experiment

variable {e : Experiment κ} {x : ℤ} {ω : Slice} {b : ℝ}

theorem empty_site {J : Prizes} (h : J.arrive x empty ≠ ⊥) :
    ∃ i ∈ J.indices, J.site i = x := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp h
  obtain ⟨i,hi,_,hk,_⟩ := Prizes.arrive_attained ha.symm
  exact ⟨i,hi,(empty_score hk).1⟩

theorem empty_diagonal (x : ℤ) : passageScore x x empty = ↑(0:ℕ) := by
  have hd : FiniteDepth empty x := ⟨0, fun _ => le_rfl⟩
  obtain ⟨k,hk,_⟩ := score_above ((Reversal.score_threshold hd
    (y := x) (k := 0)).mpr ⟨∅,Leg.wait _ _⟩)
  rwa [← (empty_score hk).2]

theorem empty_lower (he : e.Separated) (hx : e.A.arrive x empty ≠ ⊥) (b : ℝ) :
    (e.offer b x empty).Lower := by
  obtain ⟨i,hi,heq⟩ := empty_site hx
  have hr : e.B.arrive x empty = ⊥ := by
    by_contra hn
    obtain ⟨j,hj,ej⟩ := empty_site hn
    exact (he.ordered i hi j hj).ne (heq.trans ej.symm)
  change e.B.arrive x empty + ↑b ≤ _
  rw [hr,WithBot.bot_add]
  exact bot_le

theorem empty_upper (he : e.Separated) (hx : e.B.arrive x empty ≠ ⊥) (b : ℝ) :
    ¬(e.offer b x empty).Lower := by
  obtain ⟨j,hj,ej⟩ := empty_site hx
  have hl : e.A.arrive x empty = ⊥ := by
    by_contra hn
    obtain ⟨i,hi,hi'⟩ := empty_site hn
    exact (he.ordered i hi j hj).ne (hi'.trans ej.symm)
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
  simp [Offer.Lower,offer,hl,← ha]

theorem G_initial (he : e.Separated) (b : ℝ) (ω : Slice) :
    e.G b (empty,ω) = max (e.shifted ω) (e.B.free ω + b) := by
  have hd : ∀ i, FiniteDepth (empty,ω).1 i := fun _ => ⟨0,fun _ => le_rfl⟩
  apply le_antisymm
  · obtain ⟨x,hx,hg⟩ := e.G_attained b hd
    rcases active_iff.mp hx with hl|hr
    · apply le_trans _ (le_max_left _ _)
      obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hl
      obtain ⟨i,hi,k,hk,hi'⟩ := Prizes.arrive_attained ha.symm
      obtain ⟨hix,h0⟩ := empty_score hk
      change e.site i = x at hix
      rw [candidate,Offer.payoff_lower (empty_lower he hl b)] at hg
      change e.A.arrive x empty + ↑(flatLevel (x-1) ω) = _ at hg
      rw [← ha,← WithBot.coe_add,WithBot.coe_eq_coe] at hg
      rw [h0,Nat.cast_zero,zero_add] at hi'
      rw [← hg,← hi',← hix,add_comm]
      exact Finset.le_sup' (fun i => flatLevel (e.site i-1) ω + e.reward i) hi
    · apply le_trans _ (le_max_right _ _)
      obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hr
      obtain ⟨j,hj,k,hk,hj'⟩ := Prizes.arrive_attained ha.symm
      obtain ⟨hjx,h0⟩ := empty_score hk
      rw [candidate,Offer.payoff_upper (empty_upper he hr b)] at hg
      change e.B.arrive x empty + ↑b + ↑(flatLevel x ω) = _ at hg
      rw [← ha,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_eq_coe] at hg
      rw [h0,Nat.cast_zero,zero_add] at hj'
      rw [← hg,← hj',← hjx]
      linarith only [Prizes.le_free hj ω]
  · apply max_le
    · apply Finset.sup'_le e.nonempty
      intro i hi
      have hl : ↑(e.reward i) ≤ e.A.arrive (e.site i) empty := by
        simpa [A] using Prizes.le_arrive (J := e.A) hi (empty_diagonal _)
      have hn := (lt_of_lt_of_le (WithBot.bot_lt_coe _) hl).ne'
      have hg := e.le_G b hd (e.site i)
      rw [candidate,Offer.payoff_lower (empty_lower he hn b)] at hg
      apply WithBot.coe_le_coe.mp
      rw [add_comm,WithBot.coe_add]
      exact (add_le_add_left hl _).trans hg
    · obtain ⟨j,hj,he'⟩ := e.B.free_attained ω
      have hl : ↑(e.B.reward j) ≤ e.B.arrive (e.B.site j) empty := by
        simpa using Prizes.le_arrive hj (empty_diagonal _)
      have hn := (lt_of_lt_of_le (WithBot.bot_lt_coe _) hl).ne'
      have hg := e.le_G b hd (e.B.site j)
      rw [candidate,Offer.payoff_upper (empty_upper he hn b)] at hg
      apply WithBot.coe_le_coe.mp
      rw [he',add_assoc,add_comm (flatLevel _ _),WithBot.coe_add,WithBot.coe_add]
      exact (add_le_add_left (add_le_add_left hl ↑b) _).trans hg

theorem candidate_final (e : Experiment κ) (b : ℝ) (x : ℤ) (ω : Slice) :
    e.candidate b x (ω,empty) =
      max (e.A.through x (ω,empty)) (e.B.through x (ω,empty) + ↑b) := by
  simp [candidate,Offer.payoff,Offer.value,offer,Prizes.through,flatLevel,seed_empty]

theorem G_final (e : Experiment κ) (b : ℝ) (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    e.G b (ω,empty) = max (e.left ω) (e.B.free ω + b) := by
  have h := Legal.final hc hd
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_max,WithBot.coe_add,← free_A]
  apply le_antisymm
  · obtain ⟨x,_,hg⟩ := e.G_attained b h.left
    rw [← hg,candidate_final]
    simpa only [join_empty] using
      max_le_max (e.A.through_le_free h x) (add_le_add_left (e.B.through_le_free h x) (↑b))
  · obtain ⟨x,hx⟩ := e.A.wins_exists h
    obtain ⟨y,hy⟩ := e.B.wins_exists h
    apply max_le
    · have hg := e.le_G b h.left x
      rw [candidate_final,hx,join_empty] at hg
      exact (le_max_left _ _).trans hg
    · have hg := e.le_G b h.left y
      rw [candidate_final,hy,join_empty] at hg
      exact (le_max_right _ _).trans hg

end Experiment

end Response

end
end KPZ
