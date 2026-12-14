module

public import KPZ.Intervals.Kernel

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals

variable {r : History} {a b c d : ℤ} {k l : ℕ} {ω : Slice}

private theorem leg_single {i : ℤ} (h : Leg [i] a b k) :
    (b = a ∨ i = a) ∧ a-1 ≤ b ∧ b ≤ a+1 := by
  obtain ⟨w,p,he,_⟩ := h
  cases p with
  | skip _ h => cases h; simp [endpoint] at he; omega
  | act m h => cases h; cases m <;> simp [endpoint,Move.dest] at he <;> omega

/-- The two paths exchange their remaining segments at their first common site. -/
theorem exchange (hab : a ≤ b) (hcd : c ≤ d) (h : Leg r a d k) (g : Leg r b c l) :
    ∃ m n : ℕ, Leg r a c m ∧ Leg r b d n ∧ k+l ≤ m+n := by
  induction r generalizing a b k l with
  | nil =>
    obtain ⟨w,p,e,hk⟩ := h
    obtain ⟨v,q,f,hl⟩ := g
    cases p
    cases q
    simp only [endpoint,score] at e f hk hl
    have hc : c = a := by omega
    have hd : d = b := by omega
    rw [hc,hd]
    exact ⟨0,0,Leg.wait _ _,Leg.wait _ _,by omega⟩
  | cons i r ih =>
    rcases hab.eq_or_lt with rfl|hab
    · exact ⟨l,k,g,h,by omega⟩
    change Leg ([i] ++ r) a d k at h
    change Leg ([i] ++ r) b c l at g
    rw [Reversal.leg_append] at h g
    obtain ⟨x,u,v,hx,hd,hk⟩ := h
    obtain ⟨y,s,t,hy,hc,hl⟩ := g
    have hxy : x ≤ y := by
      have h1 := leg_single hx
      have h2 := leg_single hy
      omega
    obtain ⟨m,n,h1,h2,he⟩ := ih hxy hd hc
    exact ⟨u+m,s+n,hx.append h1,hy.append h2,by omega⟩

theorem passage_exchange (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hab : a ≤ b) (hcd : c ≤ d)
    (h : passageScore a d ω = ↑k) (g : passageScore b c ω = ↑l) :
    ∃ m n : ℕ, passageScore a c ω = ↑m ∧ passageScore b d ω = ↑n ∧ k+l ≤ m+n := by
  obtain ⟨A,hA⟩ := (Reversal.score_threshold (hd a)).mp h.ge
  obtain ⟨B,hB⟩ := (Reversal.score_threshold (hd b)).mp g.ge
  have h1 : Leg (ω (A ∪ B)) a d k := hA.mono (hc.sublist Finset.subset_union_left)
  have h2 : Leg (ω (A ∪ B)) b c l := hB.mono (hc.sublist Finset.subset_union_right)
  obtain ⟨u,v,hu,hv,he⟩ := exchange hab hcd h1 h2
  obtain ⟨m,hm,hu'⟩ := score_above ((Reversal.score_threshold (hd a)).mpr ⟨_,hu⟩)
  obtain ⟨n,hn,hv'⟩ := score_above ((Reversal.score_threshold (hd b)).mpr ⟨_,hv⟩)
  exact ⟨m,n,hm,hn,by omega⟩

theorem passage_planar (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x)
    (hab : a ≤ b) (hcd : c ≤ d) :
    passageScore a d ω + passageScore b c ω ≤ passageScore a c ω + passageScore b d ω := by
  cases h : passageScore a d ω using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    cases g : passageScore b c ω using WithBot.recBotCoe with
    | bot => simp
    | coe l =>
      obtain ⟨m,n,hm,hn,he⟩ := passage_exchange hc hd hab hcd h g
      rw [hm,hn]
      exact WithBot.coe_le_coe.mpr he

theorem planar_ae (t : ℝ≥0) :
    ∀ᵐ ω ∂clocks t, ∀ a b c d : ℤ, a ≤ b → c ≤ d →
      passageScore a d ω + passageScore b c ω ≤ passageScore a c ω + passageScore b d ω := by
  filter_upwards [clocks_consistent t,finite_depth t] with ω h1 h2
  exact fun _ _ _ _ h g => passage_planar h1 h2 h g

end
end KPZ.Fields
