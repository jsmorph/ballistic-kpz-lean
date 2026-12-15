module

public import KPZ.Response.PrefixOrder
public import KPZ.Response.Restricted

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

/-- A finite sequence of decisions valid in every sufficiently large box. -/
def Segment (ω : Slice) (x : ℤ) (u : List Move) : Prop :=
  ∀ᶠ B : Box in atTop, Path (ω B) x u

variable {ω : Slice} {x y : ℤ} {u : List Move} {r : History} {A : Box} {k : ℕ}

theorem inside.start (h : inside A x u) : x ∈ A := by
  cases u with
  | nil => exact h
  | cons => exact h.1

theorem inside.expand (h : inside A x u) (hp : Path (KPZ.restrict A r) x u) : Path r x u := by
  induction r generalizing x u with
  | nil => exact hp
  | cons i r ih =>
    rw [restrict_cons] at hp
    split at hp
    · cases hp with
      | skip hi hp => exact .skip hi (ih h hp)
      | act m hp => exact .act m (ih h.2 hp)
    next hi =>
      exact .skip (fun he => hi (he ▸ h.start)) (ih h hp)

theorem inside.segment (h : inside A x u) (hc : Consistent ω) (hp : Path (ω A) x u) :
    Segment ω x u := by
  filter_upwards [eventually_ge_atTop A] with B hb
  exact h.expand (by rwa [hc A B hb])

theorem Segment.at_box (h : Segment ω x u) (hc : Consistent ω) (hi : inside A x u) :
    Path (ω A) x u := by
  obtain ⟨B,hb,hp⟩ := ((eventually_ge_atTop A).and h).exists
  rw [← hc A B hb]
  exact hi.restrict hp

theorem Segment.attained (hc : Consistent ω) (hd : FiniteDepth ω x)
    (hk : passageScore x y ω = ↑k) :
    ∃ u, Segment ω x u ∧ endpoint x u = y ∧ score u = k := by
  obtain ⟨n,hn⟩ := hd
  obtain ⟨A,hA⟩ := (Reversal.score_threshold (show FiniteDepth ω x from ⟨n,hn⟩)).mp hk.ge
  let B := window 0 (n+x.natAbs)
  obtain ⟨u,hu,he,hs⟩ := hA.mono (hc.sublist (Finset.subset_union_left (s₂ := B)))
  have hl := hu.le_depth.trans (hn _)
  have hi : inside B x u := inside.of_length (by
    intro z hz
    rw [mem_window] at hz ⊢
    omega)
  have hw : score u ≤ k := by
    have h : (score u : WithBot ℕ) ≤ passageScore x y ω :=
      (Reversal.score_threshold (show FiniteDepth ω x from ⟨n,hn⟩)).mpr ⟨_,u,hu,he,le_rfl⟩
    rw [hk] at h
    exact WithBot.coe_le_coe.mp h
  exact ⟨u,hi.segment hc (by rw [← hc B (A ∪ B) Finset.subset_union_right]; exact hi.restrict hu),
    he,le_antisymm hw hs⟩

theorem Segment.measurable (x : ℤ) (u : List Move) :
    MeasurableSet {ω | Segment ω x u} := by
  simp only [Segment,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun B => MeasurableSet.iInter fun _ =>
    (Set.to_countable {r : History | Path r x u}).measurableSet.preimage
      (show Measurable (fun ω : Slice => ω B) from measurable_pi_apply B)

theorem Segment.shift_score {η : Slice} {D : Box} {t : ℤ}
    (h : Segment ω x u) (hc : Consistent ω) (hi : inside A x u)
    (he : η D = (ω A).map (Equiv.addRight t)) (hd : FiniteDepth η (x+t)) :
    ∃ n : ℕ, passageScore (x+t) (endpoint x u+t) η = ↑n ∧ score u ≤ n := by
  have hl : Leg (ω A) x (endpoint x u) (score u) := ⟨u,h.at_box hc hi,rfl,le_rfl⟩
  exact Intervals.score_above ((Reversal.score_threshold hd).mpr ⟨D,he.symm ▸ hl.shift t⟩)

end Response

end
end KPZ
