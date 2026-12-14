module

public import KPZ.Response.Link
public import KPZ.Response.Winner

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

namespace Prizes

variable {J : Prizes} {j x y : ℤ} {k : ℕ} {p : Slices}

theorem arrive_step (J : Prizes) (h : Marked p) (hk : Link j x y k) :
    J.arrive x p.1 + ↑(k:ℝ) ≤ J.arrive y (after j p).1 := by
  cases he : J.arrive x p.1 using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    obtain ⟨i,hi,l,hl,rfl⟩ := arrive_attained he
    obtain ⟨m,hm,hml⟩ := passage_join h.1.1 (h.front j).second
      ((h.front j).depth (J.site i)) hl hk.score
    apply le_trans _ (le_arrive hi hm)
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    have : (l:ℝ)+k ≤ (m:ℝ) := by exact_mod_cast hml
    linarith

theorem arrive_predecessor (h : Marked p) (hy : J.arrive y (after j p).1 ≠ ⊥) :
    ∃ x k, Link j x y k ∧ J.arrive y (after j p).1 = J.arrive x p.1 + ↑(k:ℝ) := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨i,hi,m,hm,rfl⟩ := arrive_attained ha.symm
  have hf := h.front j
  obtain ⟨x,l,k,hl,hk,rfl⟩ :=
    passage_split hf.left hf.right hf.first hf.second (hf.depth _) hm
  have he := Link.of_score hk
  refine ⟨x,k,he,le_antisymm ?_ (J.arrive_step h he)⟩
  apply le_trans _ (add_le_add_left (le_arrive hi hl) _)
  rw [← ha,← WithBot.coe_add,WithBot.coe_le_coe,Nat.cast_add]
  exact le_of_eq (by ring)

theorem arrive_fixed (J : Prizes) (h : Marked p) (hj : y ≠ j) :
    J.arrive y p.1 ≤ J.arrive y (after j p).1 := by
  simpa using J.arrive_step h (Link.skip hj)

theorem arrive_at (J : Prizes) (h : Marked p) (j : ℤ) :
    J.arrive j (after j p).1 = J.arrive j p.1 + 1 := by
  apply le_antisymm _ (by simpa using J.arrive_step h (Link.stay j))
  by_cases he : J.arrive j (after j p).1 = ⊥
  · rw [he]; exact bot_le
  obtain ⟨x,k,hk,hx⟩ := arrive_predecessor h he
  unfold Link at hk
  have ex : x = j := by omega
  have ek : k = 1 := by omega
  simp [hx,ex,ek]

theorem arrive_neighbor (J : Prizes) (h : Marked p) (hy : y = j-1 ∨ y = j+1) :
    J.arrive y (after j p).1 = max (J.arrive y p.1) (J.arrive j p.1) := by
  apply le_antisymm
  · by_cases he : J.arrive y (after j p).1 = ⊥
    · rw [he]; exact bot_le
    obtain ⟨x,k,hk,hx⟩ := arrive_predecessor h he
    unfold Link at hk
    have ex : x = y ∨ x = j := by omega
    have ek : k = 0 := by omega
    rcases ex with rfl|rfl <;> simp [hx,ek]
  · apply max_le (J.arrive_fixed h (by omega))
    have hl : Link j j y 0 := by unfold Link; omega
    simpa using J.arrive_step h hl

theorem arrive_away (J : Prizes) (h : Marked p) (hy : y < j-1 ∨ j+1 < y) :
    J.arrive y (after j p).1 = J.arrive y p.1 := by
  apply le_antisymm _ (J.arrive_fixed h (by omega))
  by_cases he : J.arrive y (after j p).1 = ⊥
  · rw [he]; exact bot_le
  obtain ⟨x,k,hk,hx⟩ := arrive_predecessor h he
  unfold Link at hk
  have ex : x = y := by omega
  have ek : k = 0 := by omega
  simp [hx,ex,ek]

theorem Wins.forward (hw : J.Wins x (before j p)) (h : Marked p)
    (hy : BestLink j x y p) : J.Wins y (after j p) := by
  obtain ⟨k,hk,he⟩ := hy
  have hf : flatLevel x (before j p).2 = (k:ℝ) + flatLevel y p.2 := by
    simp [flatLevel,he]
  apply le_antisymm (J.through_le_free (h.after j) _)
  rw [show join (after j p) = join (before j p) from (join_assoc _ _ _).symm,← hw,
    through,hf,through,WithBot.coe_add,← add_assoc]
  exact add_le_add_left (J.arrive_step h hk) _

theorem Wins.backward (hw : J.Wins y (after j p)) (h : Marked p) :
    ∃ x, J.Wins x (before j p) ∧ BestLink j x y p := by
  obtain ⟨x,k,hk,hx⟩ := arrive_predecessor h hw.reached
  have hle := hk.continue_le h
  have he : J.arrive x p.1 + ↑((k:ℝ) + flatLevel y p.2) = ↑(J.free (join (before j p))) := by
    rw [WithBot.coe_add, ← add_assoc, ← hx,
      show join (before j p) = join (after j p) from join_assoc _ _ _, ← hw]
    rfl
  have hx' := J.through_le_free (h.before j) x
  have hen : J.arrive x p.1 ≠ ⊥ := by intro e; simp [e] at he
  have hge : flatLevel x (before j p).2 ≤ (k:ℝ) + flatLevel y p.2 := by
    by_contra! hlt
    have hlt' := WithBot.add_lt_add_left hen (WithBot.coe_lt_coe.mpr hlt)
    rw [he] at hlt'
    exact hlt'.not_ge hx'
  have hf := le_antisymm hle hge
  refine ⟨x,?_,k,?_⟩
  · rw [Wins,through,← hf]
    exact he
  · refine ⟨hk,?_⟩
    unfold flatLevel at hf
    exact_mod_cast hf.symm

theorem Last.forward (hw : J.Last x (before j p)) (h : Marked p)
    (hy : LastLink j x y p) : J.Last y (after j p) := by
  refine ⟨hw.1.forward h hy.1,fun z hz => ?_⟩
  obtain ⟨u,hu,hz'⟩ := hz.backward h
  rcases (hw.2 u hu).eq_or_lt with rfl|hlt
  · exact hy.2 z hz'
  · obtain ⟨k,hk,_⟩ := hz'
    obtain ⟨l,hl,_⟩ := hy.1
    exact hk.mono hl hlt

end Prizes

end Response

end
end KPZ
