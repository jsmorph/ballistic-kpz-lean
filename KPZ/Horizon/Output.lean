module

public import KPZ.Horizon.Input

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

variable {w : Seeds} {N : ℕ → ℕ} {τ : Time} {a b : ℝ} {y : ℚ}
  {z : ℕ → Environment} {F : Passage}

def upperState (a b : ℝ) (w : Seeds) (z : ℕ → Environment) (n : ℕ) : State :=
  ((increments (sampleRows a b n w)).2,z n)

def candidate (a b : ℝ) (w : Seeds) (z : ℕ → Environment) (τ : Time) (y : ℚ) (n : ℕ) : Row :=
  fun i => pinnedLevel a b w n i + kernel τ.val y n (z n) i

theorem candidate_bound (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2)
    (hN : Tendsto N atTop atTop)
    (hp : ∃ C, ∀ᶠ j in atTop, valueAt (b+1) τ.val y w.1.1 w.1.2 z (N j) ≤ C)
    (hm : ∃ C, ∀ᶠ j in atTop, valueAt (b-1) τ.val y w.1.1 w.1.2 z (N j) ≤ C) (r : ℝ) :
    ∃ R : ℝ, ∀ᶠ j in atTop, ∀ i ∈ starts τ.val y (N j),
      r < candidate a b w z τ y (N j) i → |position (N j) i| ≤ R := by
  obtain ⟨C,hC⟩ := hp
  obtain ⟨D,hD⟩ := hm
  obtain ⟨B,hB⟩ := level_dominated hab h₁ h₂
  let H := upper a b w.1.2 w.2.2 0
  have ht := level_limit hab h₁ h₂ hN (i := fun _ => 0) (x := 0) (by simp [position])
  refine ⟨2*(B + max C D - (H-1) - r),?_⟩
  filter_upwards [hC,hD,hN.eventually hB,ht.eventually_const_lt (sub_one_lt H)]
    with j hc hd hb hh i hi hr
  have hu : max (scaledInput (b+1) (N j) w.1 i) (scaledInput (b-1) (N j) w.1 i) +
      kernel τ.val y (N j) (z (N j)) i ≤ max C D := by
    rw [← max_add_add_right]
    exact max_le_max ((bid_le hi).trans hc) ((bid_le hi).trans hd)
  rw [candidate,pinnedLevel_eq] at hr
  linarith only [hb i,hu,hr,hh]

theorem output_limit (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2)
    (hN : Tendsto N atTop atTop) (hF : KernelLimit τ z F N)
    (hl : localized τ ((pair a b (lines w)).2,F))
    (hp : ∃ C, ∀ᶠ j in atTop, valueAt (b+1) τ.val y w.1.1 w.1.2 z (N j) ≤ C)
    (hm : ∃ C, ∀ᶠ j in atTop, valueAt (b-1) τ.val y w.1.1 w.1.2 z (N j) ≤ C) :
    Tendsto (fun j => scaledOutput τ.val y (N j) (upperState a b w z (N j)))
      atTop (𝓝 (Profiles.evolve τ ((pair a b (lines w)).2,F) y)) := by
  refine moving_supremum (S := fun j => starts τ.val y (N j)) (T := univ)
    (X := fun j => position (N j)) (f := fun j => candidate a b w z τ y (N j))
    (g := offer τ ((pair a b (lines w)).2,F) y)
    ?_ ?_ ?_ (candidate_bound hab h₁ h₂ hN hp hm) ?_
  · refine Eventually.of_forall fun j r => ⟨fun hr i hi => ?_,fun hr => ?_⟩
    · exact (kernel_lower (upperState a b w z (N j)) hi).trans hr
    obtain ⟨i,hi,he⟩ := kernel_attained (upperState a b w z (N j)) τ.val y (N j)
    exact he.trans_le (hr i hi)
  · intro r
    obtain ⟨⟨x,hx⟩,hu⟩ := hl.maximizes y
    exact ⟨fun hr z _ => (hu (mem_range_self z)).trans hr,
      fun h => hx.symm.trans_le (h x (mem_univ _))⟩
  · intro x _
    exact ⟨fun j => site x (N j),hN.eventually (reachable τ.property y x),(site_limit x).comp hN⟩
  intro k i x hk _ hi
  exact ⟨mem_univ _,(pinned_limit hab h₁ h₂ (hN.comp hk) hi).add (hF y k i x hk hi)⟩

end
end KPZ.Horizon
