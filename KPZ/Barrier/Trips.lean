module

public import KPZ.Barrier.Confinement

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {n : ℕ} {ω : Sample n} {Z : Zone} {D B : Box} {P : Track}
  {S U : Set ℤ} {r s : ℝ}

def Trip (D : Box) (rs : Fin n → History) (P : Track) :=
  (∀ i, i ≤ n → P.site i ∈ D) ∧
  ∀ i : Fin n, ∃ k : ℕ, Leg (rs i) (P.site i) (P.site (i+1:ℕ)) k ∧
    P.cost (i+1:ℕ) - P.cost i = speed - k

def Crossing (D : Box) (ω : Sample n) (S U : Set ℤ) (r : ℝ) :=
  ∃ P, Trip D (fun i => ω i D) P ∧ P.site 0 ∈ S ∧ P.site n ∈ U ∧ Low P 0 n r

def Passage (ω : Sample n) (S U : Set ℤ) (r : ℝ) := ∃ D, Crossing D ω S U r

theorem crossing_measurable (D : Box) (S U : Set ℤ) (r : ℝ) :
    MeasurableSet {ω : Sample n | Crossing D ω S U r} := by
  let E := {rs : Fin n → History | ∃ P, Trip D rs P ∧ P.site 0 ∈ S ∧
    P.site n ∈ U ∧ Low P 0 n r}
  exact (grid_boxes 1 (fun _ : Fin n => D)).measurable (Set.to_countable E).measurableSet

theorem passage_measurable (S U : Set ℤ) (r : ℝ) :
    MeasurableSet {ω : Sample n | Passage ω S U r} := by
  simp only [Passage,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun D => crossing_measurable D S U r

theorem Crossing.mono (h : Crossing D ω S U r) (hrs : r ≤ s) : Crossing D ω S U s := by
  obtain ⟨P,hp,hs,hu,hl⟩ := h
  exact ⟨P,hp,hs,hu,hl.mono hrs⟩

theorem Passage.mono (h : Passage ω S U r) (hrs : r ≤ s) : Passage ω S U s := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D,hD.mono hrs⟩

theorem Crossing.widen (h : Crossing D ω S U r) (hc : Coherent ω) (hd : D ⊆ B) :
    Crossing B ω S U r := by
  obtain ⟨P,⟨hp,ht⟩,hs,hu,hl⟩ := h
  refine ⟨P,⟨fun i hi => hd (hp i hi),?_⟩,hs,hu,hl⟩
  intro i
  obtain ⟨k,hk,he⟩ := ht i
  exact ⟨k,hk.mono ((hc i).sublist hd),he⟩

theorem Walk.trip (h : Walk Z ω 0 n P) (hc : Coherent ω) :
    Trip Z.domain (fun i => ω i Z.domain) P := by
  refine ⟨fun i => h.1 i (Nat.zero_le _),?_⟩
  intro i
  obtain ⟨_,_,k,hk,he⟩ := h.2 i (Nat.zero_le _) i.isLt
  exact ⟨k,hk.mono ((hc i).sublist Finset.inter_subset_left),he⟩

theorem Trip.walk (h : Trip Z.domain (fun i => ω i Z.domain) P)
    (hc : Coherent ω) (hd : Local Z ω) : Walk Z ω 0 n P := by
  refine ⟨fun i _ => h.1 i,?_⟩
  intro i _ hi
  obtain ⟨k,⟨p,hp,he,hs⟩,hk⟩ := h.2 ⟨i,hi⟩
  have hh := (Nat.cast_le.mpr hp.le_depth).trans (hd _ _ (h.1 _ hi.le))
  have hu : dist (P.site i) (endpoint (P.site i) p) ≤ p.length := window_dist (mem_window.mpr
    ((Nat.le_add_right _ _).trans (decision_bound _ _)))
  have hl := hp.localize (B := band (P.site i) Z.radius) fun _ hz =>
    mem_band.mpr ((window_dist hz).trans hh)
  rw [← view_inter (hc _)] at hl
  rw [he] at hu
  exact ⟨hu.trans hh,hi,k,⟨p,hl,he,hs⟩,hk⟩

theorem Success.crossing (h : Success Z ω S U r) (hc : Coherent ω) :
    Crossing Z.domain ω S U r := by
  obtain ⟨P,hp,hs,hu,hl⟩ := h
  exact ⟨P,hp.trip hc,hs,hu,hl⟩

theorem Crossing.success (h : Crossing Z.domain ω S U r) (hc : Coherent ω) (hd : Local Z ω) :
    Success Z ω S U r := by
  obtain ⟨P,hp,hs,hu,hl⟩ := h
  exact ⟨P,hp.walk hc hd,hs,hu,hl⟩

end
end KPZ.Barrier
