module

public import KPZ.HeightMoments.Vertical

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Intervals HeightMoments Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ξ : Timeline} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

def Connection (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) (D : Box) (p : List ℕ) :=
  ∃ x ∈ S, ∃ y ∈ U, y ∈ D ∧ Itinerary (ξ (0,t) D) x y p

def PassageAt (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) (r : ℝ) :=
  ∃ D p, Connection t S U ξ D p ∧ Under t (ledger ξ D p) r

def clipped (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) :=
  sInf {r | 0 ≤ r ∧ (speed*t ≤ r ∨ PassageAt t S U ξ r)}

theorem PassageAt.mono (h : PassageAt t S U ξ r) (hr : r ≤ s) : PassageAt t S U ξ s := by
  obtain ⟨D,p,hp,hu⟩ := h
  exact ⟨D,p,hp,fun a ha b hb hab => (hu a ha b hb hab).trans hr⟩

theorem PassageAt.bound (h : PassageAt t S U ξ r) : clipped t S U ξ ≤ r := by
  obtain ⟨D,p,hp,hu⟩ := h
  exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨hu.nonneg,Or.inr ⟨D,p,hp,hu⟩⟩

theorem clipped_le (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) : clipped t S U ξ ≤ speed*t :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩

theorem clipped_nonneg (t : ℝ≥0) (S U : Set ℤ) (ξ : Timeline) : 0 ≤ clipped t S U ξ :=
  le_csInf ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩ (fun _ h => h.1)

theorem of_clipped_lt (h : clipped t S U ξ < r) (hr : r ≤ speed*t) : PassageAt t S U ξ r := by
  obtain ⟨s,⟨_,hs⟩,ht⟩ := exists_lt_of_csInf_lt
    (show {r | 0 ≤ r ∧ (speed*t ≤ r ∨ PassageAt t S U ξ r)}.Nonempty from
      ⟨_,mul_nonneg speed_pos.le t.coe_nonneg,Or.inl le_rfl⟩) h
  exact (hs.resolve_left (ht.trans_le hr).not_ge).mono ht.le

theorem measurable_connection (t : ℝ≥0) (S U : Set ℤ) (D : Box) (p : List ℕ) :
    MeasurableSet {ξ | Connection t S U ξ D p} := by
  have h : Measurable (fun ξ : Timeline => ξ (0,t) D) := by fun_prop
  exact h (t := {a | ∃ x ∈ S, ∃ y ∈ U, y ∈ D ∧ Itinerary a x y p}) .of_discrete

theorem measurable_passage (t : ℝ≥0) (S U : Set ℤ) (r : ℝ) :
    MeasurableSet {ξ | PassageAt t S U ξ r} := by
  simp only [PassageAt,Under,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun p =>
    (measurable_connection _ _ _ _ _).inter ?_
  exact MeasurableSet.biInter (cuts_countable t) fun a _ =>
    MeasurableSet.biInter (cuts_countable t) fun b _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

@[fun_prop] theorem measurable_clipped (t : ℝ≥0) (S U : Set ℤ) :
    Measurable (clipped t S U) := by
  apply measurable_of_Iio
  intro a
  rcases le_or_gt a (speed*t) with h|h
  · have he : clipped t S U ⁻¹' Iio a =
        ⋃ q : ℚ, {ξ | (q:ℝ) < a ∧ PassageAt t S U ξ q} := by
      ext ξ
      rw [mem_preimage,mem_Iio,mem_iUnion]
      constructor
      · intro hξ
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hξ
        exact ⟨q,hq',of_clipped_lt hq (hq'.le.trans h)⟩
      rintro ⟨q,hq,hξ⟩
      exact hξ.bound.trans_lt hq
    rw [he]
    exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (measurable_passage _ _ _ _)
  rw [eq_univ_of_forall (s := clipped t S U ⁻¹' Iio a)
    (fun ξ => (clipped_le _ _ _ ξ).trans_lt h)]
  exact MeasurableSet.univ

def rows (n : ℕ) (τ : ℝ≥0) (ξ : Timeline) : Sample n :=
  fun i => ξ (i.val*(τ:ℝ),(i.val+1:ℕ)*(τ:ℝ))

theorem rows_law (n : ℕ) (hτ : 0 < τ) :
    MeasurePreserving (rows n τ) process (grid τ n) := by
  have h : StrictMono (fun i : Fin (n+1) => (i.val:ℝ)*τ) :=
    fun _ _ hij => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (NNReal.coe_pos.mpr hτ)
  have hh := partition_law h
  unfold rows
  simpa only [grid,Fin.val_castSucc,Fin.val_succ,duration,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,add_sub_cancel_left,Real.toNNReal_coe] using hh

theorem ae_compare {A : Set Timeline} {F : Set (Sample n)} (hτ : 0 < τ)
    (hF : MeasurableSet F) (h : ∀ᵐ ξ ∂process, ξ ∈ A → rows n τ ξ ∈ F) :
    process.real A ≤ (grid τ n).real F := by
  rw [← (rows_law n hτ).measureReal_preimage hF.nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

end

end KPZ.Barrier.RealTime
