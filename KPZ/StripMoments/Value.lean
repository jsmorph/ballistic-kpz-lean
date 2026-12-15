module

public import KPZ.Barrier.Continuous.Minimum

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Intervals HeightMoments Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ξ : Timeline} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

def Through (D : Box) (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) (r : ℝ) :=
  ∃ p, Connection t S U ξ D p ∧ Under t (ledger ξ D p) r

def stripValue (D : Box) (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) :=
  sInf {r | 0 ≤ r ∧ (speed*t ≤ r ∨ Through D t S U ξ r)}

theorem Through.mono (h : Through D t S U ξ r) (hr : r ≤ s) : Through D t S U ξ s := by
  obtain ⟨p,hp,hu⟩ := h
  exact ⟨p,hp,fun a ha b hb hab => (hu a ha b hb hab).trans hr⟩

theorem Through.bound (h : Through D t S U ξ r) : stripValue D t S U ξ ≤ r := by
  obtain ⟨p,hp,hu⟩ := h
  exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨hu.nonneg,Or.inr ⟨p,hp,hu⟩⟩

theorem stripValue_le (D : Box) (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) : stripValue D t S U ξ ≤ speed*t :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩

theorem stripValue_nonneg (D : Box) (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) : 0 ≤ stripValue D t S U ξ :=
  le_csInf ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩ (fun _ h => h.1)

theorem of_stripValue_lt (h : stripValue D t S U ξ < r) (hr : r ≤ speed*t) : Through D t S U ξ r := by
  obtain ⟨s,⟨_,hs⟩,ht⟩ := exists_lt_of_csInf_lt
    (show {r | 0 ≤ r ∧ (speed*t ≤ r ∨ Through D t S U ξ r)}.Nonempty from
      ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩) h
  exact (hs.resolve_left (ht.trans_le hr).not_ge).mono ht.le

theorem measurable_through (D : Box) (t : ℝ≥0) (S U : Set ℤ) (r : ℝ) :
    MeasurableSet {ξ | Through D t S U ξ r} := by
  simp only [Through,Under,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.iUnion fun p =>
    (measurable_connection _ _ _ _ _).inter ?_
  exact MeasurableSet.biInter (cuts_countable t) fun a _ =>
    MeasurableSet.biInter (cuts_countable t) fun b _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

@[fun_prop] theorem measurable_stripValue (D : Box) (t : ℝ≥0) (S U : Set ℤ) :
    Measurable (stripValue D t S U) := by
  apply measurable_of_Iio
  intro a
  rcases le_or_gt a (speed*t) with h|h
  · have he : stripValue D t S U ⁻¹' Iio a =
        ⋃ q : ℚ, {ξ | (q:ℝ) < a ∧ Through D t S U ξ q} := by
      ext ξ
      rw [mem_preimage,mem_Iio,mem_iUnion]
      constructor
      · intro hξ
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hξ
        exact ⟨q,hq',of_stripValue_lt hq (hq'.le.trans h)⟩
      rintro ⟨q,hq,hξ⟩
      exact hξ.bound.trans_lt hq
    rw [he]
    exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (measurable_through _ _ _ _ _)
  rw [eq_univ_of_forall (s := stripValue D t S U ⁻¹' Iio a)
    (fun ξ => (stripValue_le _ _ _ _ ξ).trans_lt h)]
  exact MeasurableSet.univ

def stripValues (D : Box) (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) :=
  {r | ∃ p, Connection t S U ξ D p ∧ r = sSup (boundaryCosts t (ledger ξ D p))}

theorem strip_minimum (D : Box) (h : Ordered t ξ) (hd : ∀ x, FiniteDepth (ξ (0,t)) x)
    (hS : S.Finite) (U : Set ℤ) :
    IsLeast (insert (speed*t) (stripValues D t S U ξ)) (stripValue D t S U ξ) := by
  have hf : (stripValues D t S U ξ).Finite := (finite_costs h hd hS U).subset
    (by rintro _ ⟨p,hp,hr⟩; exact ⟨D,p,hp,hr⟩)
  have hf := hf.insert (speed*t)
  obtain ⟨r,hr,hmin⟩ := hf.toFinset.exists_min_image id
    ⟨_,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have hm : IsLeast (insert (speed*t) (stripValues D t S U ξ)) r :=
    ⟨hf.mem_toFinset.mp hr,fun _ hz => hmin _ (hf.mem_toFinset.mpr hz)⟩
  have h₀ : r ≤ speed*t := hm.2 (mem_insert _ _)
  suffices stripValue D t S U ξ = r by exact this.symm ▸ hm
  apply le_antisymm
  · rcases hm.1 with he|⟨p,hp,rfl⟩
    · exact (stripValue_le _ _ _ _ _).trans_eq he.symm
    rw [← (extend_spec (h.monotone D p)).suprema.2]
    exact Through.bound ⟨p,hp,under_iff.mpr (h.lub D p).1⟩
  apply le_csInf
  · exact ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩
  rintro _ ⟨_,hu|⟨p,hp,hu⟩⟩
  · exact h₀.trans hu
  exact (hm.2 (mem_insert_of_mem _ ⟨p,hp,(extend_spec (h.monotone D p)).suprema.2⟩)).trans
    ((h.lub D p).2 (under_iff.mp hu))

end

end KPZ.Barrier.RealTime
