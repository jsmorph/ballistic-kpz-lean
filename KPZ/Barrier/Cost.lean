module

public import KPZ.Barrier.Outer

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {n : ℕ} {ω : Sample n} {S U : Set ℤ} {D : Box} {r : ℝ}

def capped (n : ℕ) (f : ℝ → Prop) := sInf {s : ℝ | 0 ≤ s ∧ (speed*n ≤ s ∨ f s)}

def cost (S U : Set ℤ) (ω : Sample n) := capped n (Passage ω S U)

def stripCost (D : Box) (S U : Set ℤ) (ω : Sample n) := capped n (Crossing D ω S U)

theorem capped_le {f : ℝ → Prop} (hr : 0 ≤ r) (h : speed*n ≤ r ∨ f r) :
    capped n f ≤ r := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hr,h⟩

theorem capped_upper (n : ℕ) (f : ℝ → Prop) : capped n f ≤ speed*n :=
  capped_le (mul_nonneg speed_pos.le (Nat.cast_nonneg _)) (.inl le_rfl)

theorem capped_nonneg (n : ℕ) (f : ℝ → Prop) : 0 ≤ capped n f :=
  le_csInf ⟨_,mul_nonneg speed_pos.le (Nat.cast_nonneg _),Or.inl le_rfl⟩ (fun _ h => h.1)

theorem of_capped_lt {f : ℝ → Prop} (hm : Monotone f)
    (hc : capped n f < r) (hr : r ≤ speed*n) : f r := by
  obtain ⟨s,⟨_,hs⟩,ht⟩ := exists_lt_of_csInf_lt
    (show {s : ℝ | 0 ≤ s ∧ (speed*n ≤ s ∨ f s)}.Nonempty from
      ⟨_,mul_nonneg speed_pos.le (Nat.cast_nonneg _),Or.inl le_rfl⟩) hc
  exact hm ht.le (hs.resolve_left (ht.trans_le hr).not_ge)

theorem capped_measurable (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → Prop}
    (hm : ∀ ω, Monotone (f ω)) (hf : ∀ s, MeasurableSet {ω | f ω s}) :
    Measurable (fun ω => capped n (f ω)) := by
  apply measurable_of_Iio
  intro a
  have he : (fun ω => capped n (f ω)) ⁻¹' Set.Iio a =
      ⋃ q : ℚ, {ω | 0 ≤ (q:ℝ) ∧ (q:ℝ) < a ∧ (speed*n ≤ q ∨ f ω q)} := by
    ext ω
    rw [Set.mem_preimage,Set.mem_Iio,Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
      refine ⟨q,(capped_nonneg _ _).trans hq.le,hq',?_⟩
      exact (le_total (speed*n) q).imp_right (of_capped_lt (hm ω) hq)
    rintro ⟨q,hq,hq',hs⟩
    exact (capped_le hq hs).trans_lt hq'
  rw [he]
  simp only [Set.ofPred_and,Set.ofPred_or]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).union (hf q)))

theorem cost_measurable (S U : Set ℤ) : Measurable (cost (n := n) S U) :=
  capped_measurable n (f := fun ω => Passage ω S U)
    (fun _ _ _ h h' => h'.mono h) (passage_measurable S U)

theorem stripCost_measurable (D : Box) (S U : Set ℤ) :
    Measurable (stripCost (n := n) D S U) :=
  capped_measurable n (f := fun ω => Crossing D ω S U)
    (fun _ _ _ h h' => h'.mono h) (crossing_measurable D S U)

theorem Crossing.nonneg (h : Crossing D ω S U r) : 0 ≤ r := by
  obtain ⟨_,_,_,_,hl⟩ := h
  exact hl.nonneg (Nat.zero_le n)

theorem Crossing.bound (h : Crossing D ω S U r) : stripCost D S U ω ≤ r :=
  capped_le h.nonneg (.inr h)

theorem Passage.bound (h : Passage ω S U r) : cost S U ω ≤ r := by
  obtain ⟨D,hD⟩ := h
  exact capped_le hD.nonneg (.inr ⟨D,hD⟩)

theorem passage_of_cost_lt (h : cost S U ω < r) (hr : r ≤ speed*n) : Passage ω S U r :=
  of_capped_lt (f := Passage ω S U) (fun _ _ h h' => h'.mono h) h hr

theorem crossing_of_cost_lt (h : stripCost D S U ω < r) (hr : r ≤ speed*n) :
    Crossing D ω S U r :=
  of_capped_lt (f := Crossing D ω S U) (fun _ _ h h' => h'.mono h) h hr

theorem cost_le_stripCost (D : Box) (S U : Set ℤ) (ω : Sample n) :
    cost S U ω ≤ stripCost D S U ω := by
  by_contra! hh
  have h₀ : cost S U ω ≤ speed*n := capped_upper _ _
  obtain ⟨s,hs,hs'⟩ := exists_between hh
  have h := crossing_of_cost_lt hs (hs'.le.trans h₀)
  exact hs'.not_ge (Passage.bound ⟨D,h⟩)

theorem strip_cost_tail (h : r < |stripCost D S U ω|) : BigCost D ω S U r := by
  rw [abs_of_nonneg (show 0 ≤ stripCost D S U ω from capped_nonneg _ _)] at h
  exact ⟨h.trans_le (capped_upper _ _),fun hh => h.not_ge hh.bound⟩

end
end KPZ.Barrier
