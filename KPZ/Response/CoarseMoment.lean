module

public import KPZ.Response.CoarseCharge

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

open Calibration
open scoped ENNReal

variable {ι : Type} {R : ι → Frame}
    {D j : ℕ} {t : ℝ≥0} {b C ξ L : ℝ} {M : ℝ≥0∞}

/-- The tests are fixed on a countable set of centers.  A subsequent
choice of a finite subfamily, the two objectives, the horizon, and an
event in the exterior is unrestricted. -/
def Estimate (R : ι → Frame) (D j : ℕ) (ξ K : ℝ) (M : ℝ≥0∞) :=
  ∃ S₀ : Set ℝ, S₀.Countable ∧ ∀ S : Set ℝ, S₀ ⊆ S → S.Countable →
    ∃ T : ι → Set Input, (∀ i, Test (R i) (T i) ξ) ∧
      ∀ s : Finset ι, Packed s R D → ∀ (N : ℝ) (J P : Problem N) (U : Set Input),
        Data R (Band.cuts S) s J P U →
        moment s U (screened R (Band.cuts S) K J P T) j ≤ M * law U

theorem estimate_zero (R : ι → Frame) (D : ℕ) (hξ : 0 ≤ ξ) (K : ℝ) :
    Estimate R D 0 ξ K 1 := by
  refine ⟨∅,Set.countable_empty,fun _ _ _ => ⟨fun _ => Set.univ,fun i => ?_,?_⟩⟩
  · exact ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl,by simpa using hξ⟩
  intro s _ N J P U _
  simp [moment]

variable [Countable ι]

private theorem cover_cuts (R : ι → Frame) (b : ℝ) :
    ∃ S₀ : Set ℝ, S₀.Countable ∧ ∀ S, S₀ ⊆ S → Supports R S b := by
  let A := fun i => insert ((R i).u+b) (Band.grid (R i).u ((R i).u+b))
  have h (i : ι) : (A i).Countable := (grid_countable _ _).insert _
  refine ⟨⋃ i, A i,Set.countable_iUnion h,?_⟩
  intro S hS i
  have hi := (Set.subset_iUnion A i).trans (hS.trans (subset_cuts _))
  exact ⟨hi (Set.mem_insert _ _),fun _ he => hi (Set.mem_insert_of_mem _ he)⟩

theorem Estimate.step (hr : Uniform R t)
    (h : Estimate R D j (ξ/2) ((L+6*C)*beta t) M)
    (ht : 1 ≤ (t:ℝ)) (hb : 0 ≤ b) (hb' : b ≤ t) (hc : 0 < C) (hl : 0 < L)
    (hd : ∀ S : Set ℝ, S.Countable → ∀ i, Nonempty (Change (R i) S b C (ξ/2) L)) :
    Estimate R D (j+1) ξ (C*beta t) (stepConstant D j L M) := by
  obtain ⟨A,ha,h₁⟩ := h
  obtain ⟨B,hb₀,h₂⟩ := cover_cuts R b
  refine ⟨A ∪ B,ha.union hb₀,?_⟩
  intro S hS hs
  obtain ⟨T,hT,hm⟩ := h₁ S (Set.subset_union_left.trans hS) hs
  have hsup := h₂ S (Set.subset_union_right.trans hS)
  let d := fun i => Classical.choice (hd S hs i)
  refine ⟨together d T,test_together hr hb' d hT,?_⟩
  intro s hp N J P U h
  exact h.step hr hs hsup hp ht hb hb' hc hl d hT (hm s hp N J P U h)

/-- Conditional coarse encounter moments in §27.  The two exterior
cuts are u−2t and u+4t, so the earlier successful middle contains
the later band. -/
theorem coarse_moment (D j : ℕ) (hc : 1 ≤ C) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ᶠ t : ℝ≥0 in atTop,
      ∀ {α : Type} [Countable α] (R : α → Frame), Uniform R t →
        Estimate R D j ξ (C*beta t) M := by
  induction j generalizing C ξ with
  | zero =>
    exact ⟨1,ENNReal.one_ne_top,Eventually.of_forall fun _ _ _ R _ =>
      estimate_zero R D hξ.le _⟩
  | succ j ih =>
    have h₁ : 1 ≤ 100*C := by linarith
    have h₂ : 0 < ξ/2 := by linarith
    have h₃ : ξ/2 ≤ 1 := by linarith
    obtain ⟨L,hl,hd⟩ := encounter_change h₁ h₂ h₃
    obtain ⟨M,hm,hh⟩ := ih (C := L+6*C) (by linarith) h₂ h₃
    refine ⟨stepConstant D j L M,by unfold stepConstant; finiteness,?_⟩
    filter_upwards [hd,hh,eventually_ge_atTop 1] with t he he' ht
    intro α _ R hr
    obtain ⟨b,hb,hb',h₄⟩ := he
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    apply Estimate.step (b := b) hr (he' R hr) ht' hb.le (by linarith)
      (by linarith) hl
    intro S hs i
    unfold Change
    rw [hr.time]
    exact h₄ _ _ _ (cuts_countable hs)

end Coarse

end Coordinates

end Response

end
end KPZ
