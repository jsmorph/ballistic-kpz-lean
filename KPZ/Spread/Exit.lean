module

public import KPZ.Scores

@[expose] public section

namespace KPZ.Spread

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section

variable {R n k l : ℕ} {r : History} {w : List Move} {x : ℤ} {ω : Slice}

theorem boundary_split (h : Path r x w) (hx : x.natAbs ≤ R) :
    Path (restrict (window 0 R) r) x w ∨
      ∃ u v p q, r = u ++ v ∧ w = p ++ q ∧ Path u x p ∧
        (endpoint x p).natAbs = R ∧ Path v (endpoint x p) q := by
  induction h with
  | nil => exact Or.inl (.nil _)
  | @skip i x r w ne h ih =>
    rcases ih hx with hp|⟨u,v,p,q,rfl,rfl,hu,he,hv⟩
    · left
      rw [restrict_cons]
      split
      · exact .skip ne hp
      exact hp
    exact Or.inr ⟨i::u,v,p,q,rfl,rfl,.skip ne hu,he,hv⟩
  | @act x r w a h ih =>
    rcases hx.eq_or_lt with he|hl
    · exact Or.inr ⟨[],x::r,[],a::w,rfl,rfl,.nil _,he,.act a h⟩
    have hd : (a.dest x).natAbs ≤ R := by cases a <;> simp [Move.dest] <;> omega
    rcases ih hd with hp|⟨u,v,p,q,rfl,rfl,hu,he,hv⟩
    · left
      rw [restrict_cons,ite_eq_left (by simpa using hx : x ∈ window 0 R)]
      exact .act a hp
    exact Or.inr ⟨x::u,v,a::p,q,rfl,rfl,.act a hu,he,hv⟩

def through (x : ℤ) (k l : ℕ) : Set Slice :=
  {ω | ∃ B u v, ω B = u ++ v ∧ (point x k).hit u ∧ l ≤ best v x}

theorem measurable_through (x : ℤ) (k l : ℕ) : MeasurableSet (through x k l) := by
  rw [through,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro B
  exact (show MeasurableSet {r : History | ∃ u v, r = u ++ v ∧ (point x k).hit u ∧
    l ≤ best v x} from .of_discrete).preimage (show Measurable (fun ω : Slice => ω B) from measurable_pi_apply B)

theorem exit_through (hc : Consistent ω) (hd : FiniteDepth ω 0)
    (he : best (ω (window 0 R)) 0 ≠ seed 0 ω) (hn : n ≤ seed 0 ω) :
    ∃ x : ℤ, x.natAbs = R ∧ ∃ k ≤ n, ω ∈ through x k (n-k) := by
  obtain ⟨A,w,hp,hs⟩ := hd.attained
  let B := A ∪ window 0 R
  obtain ⟨p,h,e⟩ := best_attained (ω B) 0
  have ht : seed 0 ω ≤ score p :=
    hs.ge.trans (hp.le_best.trans ((best_mono (hc.sublist Finset.subset_union_left) _).trans_eq e))
  rcases boundary_split h (by simp : (0:ℤ).natAbs ≤ R) with hr|⟨u,v,p,q,he',rfl,hu,hx,hv⟩
  · rw [hc _ B Finset.subset_union_right] at hr
    exact (he (le_antisymm (hd.le_seed _) (ht.trans hr.le_best))).elim
  rw [score_append] at ht
  refine ⟨_,hx,min n (score p),min_le_left _ _,B,u,v,he',
    ⟨p,hu,rfl,min_le_right _ _⟩,?_⟩
  exact le_trans (by omega : n - min n (score p) ≤ score q) hv.le_best

theorem through_prefix (h : ω ∈ through x k l) : (point x k).arrived ω := by
  obtain ⟨B,u,v,he,hu,_⟩ := h
  exact ⟨B,(point x k).mono (he.symm ▸ List.sublist_append_left u v) hu⟩

theorem through_cut {η : Slice} (h : join (ω,η) ∈ through x k l) (hd : FiniteDepth η x) :
    (point x k).arrived ω ∨ l ≤ seed x η := by
  obtain ⟨B,u,v,he,hu,hv⟩ := h
  change ω B ++ η B = u ++ v at he
  rcases List.append_eq_append_iff.mp he with ⟨s,_,e⟩|⟨s,e,_⟩
  · right
    apply hv.trans
    apply le_trans _ (hd.le_seed B)
    rw [e]
    exact best_mono (List.sublist_append_right _ _) _
  left
  refine ⟨B,?_⟩
  rw [e]
  exact (point x k).mono (List.sublist_append_left _ _) hu

end
end KPZ.Spread
