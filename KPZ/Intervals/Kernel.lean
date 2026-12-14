module

public import KPZ.Intervals.Height

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {ω η : Slice} {x y z : ℤ} {k l m : ℕ}

theorem score_above {s : WithBot ℕ} (h : (k : WithBot ℕ) ≤ s) :
    ∃ n : ℕ, s = ↑n ∧ k ≤ n := by
  cases s using WithBot.recBotCoe with
  | bot => exact (WithBot.not_coe_le_bot _ h).elim
  | coe n => exact ⟨n,rfl,WithBot.coe_le_coe.mp h⟩

theorem offer_le_flow (hω : Regular ω) (f : Profile)
    (h : passageScore y x (reverse ω) = ↑k) :
    f x + (k : ℤ) ≤ flow f ω y := by
  obtain ⟨B,w,p,he,hs⟩ := score_has_path h
  obtain ⟨A,hA,hf⟩ := ((eventually_ge_atTop B).and (stabilizes hω y)).exists
  have hu := (p.le_height 1 f).trans (evolve_mono (hω.1.sublist hA) f y)
  rw [he,hs,nsmul_one] at hu
  rw [← hf]
  simpa [reverse] using hu

theorem flow_attained (hω : Regular ω) (f : Profile) (y : ℤ) :
    ∃ x k, passageScore y x (reverse ω) = ↑(k : ℕ) ∧ flow f ω y = f x + (k : ℤ) := by
  obtain ⟨B,hB⟩ := (stabilizes hω y).exists
  obtain ⟨w,p,e⟩ := height_attained 1 f (reverse ω B) y
  have hs : (score w : WithBot ℕ) ≤ passageScore y (endpoint y w) (reverse ω) :=
    (Reversal.score_threshold (hω.2 y)).mpr ⟨B,w,p,rfl,le_rfl⟩
  obtain ⟨k,hk,hl⟩ := score_above hs
  refine ⟨_,k,hk,le_antisymm ?_ (offer_le_flow hω f hk)⟩
  simp only [reverse,List.reverse_reverse,nsmul_one,hB] at e
  exact e.le.trans (add_le_add le_rfl (Int.ofNat_le.mpr hl))

theorem flow_variational (hω : Regular ω) (f : Profile) (y : ℤ) :
    IsGreatest {v : ℤ | ∃ x k, passageScore y x (reverse ω) = ↑(k : ℕ) ∧
      v = f x + (k : ℤ)} (flow f ω y) := by
  refine ⟨flow_attained hω f y,?_⟩
  rintro _ ⟨x,k,hk,rfl⟩
  exact offer_le_flow hω f hk

theorem score_support (hω : FiniteDepth ω y) :
    ∃ n : ℕ, ∀ x k, passageScore y x ω = ↑(k : ℕ) → (x-y).natAbs + k ≤ n := by
  obtain ⟨n,hn⟩ := hω
  refine ⟨n,?_⟩
  intro x k hk
  obtain ⟨B,w,p,he,hs⟩ := score_has_path hk
  rw [← he,← hs]
  exact (decision_bound y w).trans (p.le_depth.trans (hn B))

theorem passage_join (hω : Consistent ω) (hη : Consistent η)
    (hj : FiniteDepth (join (ω,η)) x)
    (hk : passageScore x y ω = ↑k) (hl : passageScore y z η = ↑l) :
    ∃ n : ℕ, passageScore x z (join (ω,η)) = ↑n ∧ k+l ≤ n := by
  apply score_above
  apply (Reversal.score_threshold hj).mpr
  obtain ⟨A,w,p,he,hs⟩ := score_has_path hk
  obtain ⟨B,v,q,hf,ht⟩ := score_has_path hl
  have h1 : Leg (ω A) x y k := ⟨w,p,he,hs.ge⟩
  have h2 : Leg (η B) y z l := ⟨v,q,hf,ht.ge⟩
  exact ⟨A ∪ B,(h1.mono (hω.sublist Finset.subset_union_left)).append
    (h2.mono (hη.sublist Finset.subset_union_right))⟩

theorem passage_split (hd : ∀ i, FiniteDepth ω i) (he : ∀ i, FiniteDepth η i)
    (hω : Consistent ω) (hη : Consistent η) (hj : FiniteDepth (join (ω,η)) x)
    (hm : passageScore x z (join (ω,η)) = ↑m) :
    ∃ y k l, passageScore x y ω = ↑(k : ℕ) ∧ passageScore y z η = ↑(l : ℕ) ∧ m = k+l := by
  obtain ⟨B,hB⟩ := (Reversal.score_threshold hj (y := z) (k := m)).mp hm.ge
  change Leg (ω B ++ η B) x z m at hB
  rw [Reversal.leg_append] at hB
  obtain ⟨y,a,b,ha,hb,hl⟩ := hB
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold (hd x)).mpr ⟨B,ha⟩)
  obtain ⟨l,hl',hl''⟩ := score_above ((Reversal.score_threshold (he y)).mpr ⟨B,hb⟩)
  obtain ⟨n,hn,hge⟩ := passage_join hω hη hj hk hl'
  have hmn : m = n := WithBot.coe_eq_coe.mp (hm.symm.trans hn)
  exact ⟨y,k,l,hk,hl',by omega⟩

end
end KPZ.Intervals
