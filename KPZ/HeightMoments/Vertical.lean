module

public import KPZ.HeightMoments.Portions
public import KPZ.Intervals.Independent

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Set

variable {t : ℝ≥0} {ξ : Timeline} {D : Box} {p : List ℕ} {r : ℝ}

def ledger (ξ : Timeline) (D : Box) (p : List ℕ) (a : ℝ) : ℝ :=
  earned p (ξ (0,a) D).length

def Returns (t : ℝ≥0) (ξ : Timeline) (D : Box) (p : List ℕ) :=
  (0:ℤ) ∈ D ∧ Itinerary (ξ (0,t) D) 0 0 p

def feasible (t : ℝ≥0) (ξ : Timeline) (r : ℝ) :=
  ∃ D p, Returns t ξ D p ∧ Under t (ledger ξ D p) r

/-- The minimum maximal signed subcost of a path from 0 back to 0. -/
def Z (t : ℝ≥0) (ξ : Timeline) := sInf {r : ℝ | feasible t ξ r}

theorem feasible_exists (t : ℝ≥0) (ξ : Timeline) : ∃ r, feasible t ξ r := by
  obtain ⟨p,hp,_⟩ := itinerary_of_leg (Leg.wait (ξ (0,t) {0}) 0)
  refine ⟨speed*t+p.sum,{0},p,⟨Finset.mem_singleton_self _,hp⟩,?_⟩
  intro a ha b hb _
  have h : speed*(b-a) ≤ speed*t := mul_le_mul_of_nonneg_left
    ((sub_le_self _ (cuts_sub _ ha).1).trans (cuts_sub _ hb).2) speed_pos.le
  have h₁ : ledger ξ {0} p a ≤ p.sum := earned_upper _ _
  have h₂ : 0 ≤ ledger ξ {0} p b := Nat.cast_nonneg _
  linarith only [h,h₁,h₂]

theorem feasible_nonneg (h : feasible t ξ r) : 0 ≤ r := by
  obtain ⟨_,_,_,hr⟩ := h
  exact hr.nonneg

theorem Z_nonneg (t : ℝ≥0) (ξ : Timeline) : 0 ≤ Z t ξ :=
  le_csInf (feasible_exists _ _) fun _ h => feasible_nonneg h

theorem Z_le (h : feasible t ξ r) : Z t ξ ≤ r :=
  csInf_le ⟨0,fun _ hr => feasible_nonneg hr⟩ h

@[fun_prop] theorem measurable_ledger (D : Box) (p : List ℕ) (a : ℝ) :
    Measurable (fun ξ => ledger ξ D p a) :=
  (show Measurable (fun r : History => earned p r.length) from .of_discrete).comp
    ((measurable_pi_apply D).comp (measurable_pi_apply (0,a)))

theorem measurable_returns (t : ℝ≥0) (D : Box) (p : List ℕ) :
    MeasurableSet {ξ | Returns t ξ D p} := by
  simp only [Returns,Set.ofPred_and]
  have h : Measurable (fun ξ : Timeline => ξ (0,t) D) := by fun_prop
  exact (MeasurableSet.const _).inter (h (t := {r | Itinerary r 0 0 p}) .of_discrete)

theorem measurable_feasible (t : ℝ≥0) (r : ℝ) : MeasurableSet {ξ | feasible t ξ r} := by
  simp only [feasible,Under,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun p =>
    (measurable_returns _ _ _).inter ?_
  exact MeasurableSet.biInter (cuts_countable t) fun a _ =>
    MeasurableSet.biInter (cuts_countable t) fun b _ =>
      MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

@[fun_prop] theorem measurable_Z (t : ℝ≥0) : Measurable (Z t) := by
  apply measurable_of_Iio
  intro a
  have h : Z t ⁻¹' Iio a = ⋃ q : ℚ, {ξ | (q:ℝ) < a ∧ feasible t ξ q} := by
    ext ξ
    rw [mem_preimage,mem_Iio,mem_iUnion]
    constructor
    · intro h
      obtain ⟨r,⟨D,p,hp,hr⟩,ha⟩ := exists_lt_of_csInf_lt
        (show {r | feasible t ξ r}.Nonempty from feasible_exists _ _) h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
      exact ⟨q,hq',D,p,hp,fun i hi j hj hij => (hr i hi j hj hij).trans hq.le⟩
    rintro ⟨q,hq,hr⟩
    exact (Z_le hr).trans_lt hq
  rw [h]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (measurable_feasible _ _)

end
end KPZ.HeightMoments
