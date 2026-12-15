module

public import KPZ.Corner.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

namespace KPZ.Corner

open MeasureTheory
noncomputable section

variable {Ω : Type*} {T : Cell → Ω → ℝ} {D : Shape} {x : Cell} {ω : Ω} {t : ℝ}

def finish (T : Cell → Ω → ℝ) (D : Shape) (ω : Ω) : ℝ :=
  (insert 0 (D.image fun x => T x ω)).max' (Finset.insert_nonempty _ _)

theorem finish_le : finish T D ω ≤ t ↔ 0 ≤ t ∧ ∀ x ∈ D, T x ω ≤ t := by
  simp only [finish,Finset.max'_le_iff,Finset.forall_mem_insert,Finset.forall_mem_image]

theorem finish_nonneg (T : Cell → Ω → ℝ) (D : Shape) (ω : Ω) : 0 ≤ finish T D ω :=
  (finish_le.mp (le_refl (finish T D ω))).1

theorem le_finish (T : Cell → Ω → ℝ) (ω : Ω) (hx : x ∈ D) : T x ω ≤ finish T D ω :=
  (finish_le.mp (le_refl (finish T D ω))).2 _ hx

@[simp] theorem finish_empty (T : Cell → Ω → ℝ) (ω : Ω) : finish T ∅ ω = 0 :=
  le_antisymm (finish_le.mpr ⟨le_rfl,by simp⟩) (finish_nonneg _ _ _)

theorem finish_erase (T : Cell → Ω → ℝ) (ω : Ω) (hx : x ∈ D) :
    finish T D ω = max (finish T (D.erase x) ω) (T x ω) := by
  refine le_antisymm (finish_le.mpr ⟨(finish_nonneg _ _ _).trans (le_max_left _ _),?_⟩)
    (max_le (finish_le.mpr ⟨finish_nonneg _ _ _,fun y hy =>
      le_finish T ω (Finset.mem_of_mem_erase hy)⟩) (le_finish T ω hx))
  intro y hy
  by_cases he : y = x
  · rw [he]
    exact le_max_right _ _
  exact le_max_of_le_left (le_finish T ω (Finset.mem_erase.mpr ⟨he,hy⟩))

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_finish (hm : ∀ x, Measurable (T x)) (D : Shape) :
    Measurable (finish T D) := by
  apply measurable_of_Iic
  intro t
  change MeasurableSet {ω | finish T D ω ≤ t}
  simp only [finish_le,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
    measurableSet_le (hm x) measurable_const)

def completion (P : Measure Ω) (T : Cell → Ω → ℝ) (D : Shape) (t : ℝ) :=
  P.real {ω | finish T D ω ≤ t}

theorem completion_mono [IsFiniteMeasure P] (D : Shape) :
    Monotone (completion P T D) := fun _ _ h => measureReal_mono fun _ hω => hω.trans h

theorem completion_empty [IsProbabilityMeasure P] (ht : 0 ≤ t) :
    completion P T ∅ t = 1 := by
  simp [completion,ht]

end

end KPZ.Corner
