module

public import KPZ.RealMotion.Measurable
public import KPZ.MarkedRows.First

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {m : ℝ≥0}

/-- The countably many deterministic clock restrictions used by the estimate.
All intervals lie in [−m,m]. -/
def observe (m : ℝ≥0) (ρ : Timeline) (x : Interval) : Slice := by
  classical
  exact if x.1 ∈ tests m ∧ x.2 ∈ tests m ∧ x.1 < x.2 then ρ x else fun _ => []

theorem measurable_observe (m : ℝ≥0) : Measurable (observe m) := by
  apply Measurable.of_eval
  intro x
  unfold observe
  split
  · exact measurable_pi_apply _
  exact measurable_const

theorem observe_eq {ω' : Timeline} (h : ∀ a d : ℝ, -(m:ℝ) ≤ a → a < d → d ≤ m →
    ρ (a,d) = ω' (a,d)) : observe m ρ = observe m ω' := by
  funext x
  unfold observe
  split
  · next he => exact h _ _ he.1.2.1 he.2.2 he.2.1.2.2
  rfl

private theorem observed :
    Master q ε C p (tests m) n r (observe m ρ) ↔ Master q ε C p (tests m) n r ρ := by
  constructor <;> intro h a d ha hd hl hat hu i o R hR <;>
    simpa [observe,ha,hd,hat] using h ha hd hl hat hu i o R hR

theorem amplitude (hC : 1 ≤ C) (hp : 1 ≤ p) (hn : 1 ≤ n)
    (h : ∀ r : ℝ, 1 ≤ r → Except process (C*exp (-r)) (Master q ε C p (tests m) n r)) :
    ∃ F : Timeline → ℝ, Measurable F ∧ (∀ ξ, 1 ≤ F ξ) ∧
      (∀ r : ℝ, 1 ≤ r → process.real {ρ | r < F (observe m ρ)} ≤ C*exp 1*exp (-r)) ∧
      ∀ᵐ ρ ∂process, Master q ε C p (tests m) n (F (observe m ρ)) ρ := by
  let μ := process.map (observe m)
  have hm := measurable_observe m
  have hm' : MeasurePreserving (observe m) process μ := ⟨hm,rfl⟩
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let P (u : ℝ) := Master q ε C p (tests m) n (max 1 u)
  have hS : (tests m).Countable := (countable_cuts m).mono Set.inter_subset_left
  have hp' (u) : MeasurableSet {ξ | P u ξ} :=
    measurable_master q ε hS hC hp hn (le_max_left _ _)
  have ht (u : ℝ) (hu : 1 ≤ u) : μ.real {ξ | ¬P u ξ} ≤ C*exp (-u) := by
    rw [← hm'.measureReal_preimage (s := {ξ | ¬ P u ξ}) (hp' u).compl.nullMeasurableSet]
    simpa [P,max_eq_right hu,Set.preimage,observed,Comparison.Endpoint.Except] using h u hu
  obtain ⟨Y,hY,_,htail,hy⟩ := MarkedRows.mark (zero_le_one.trans hC) P hp' ht
  refine ⟨fun ξ => max 1 (Y ξ),measurable_const.max hY,fun _ => le_max_left _ _,?_,?_⟩
  · intro r hr
    apply le_trans _ (htail r hr)
    rw [← hm'.measureReal_preimage (measurableSet_lt measurable_const hY).nullMeasurableSet]
    exact measureReal_mono fun ξ hξ => (lt_max_iff.mp hξ).resolve_left (not_lt.mpr hr)
  filter_upwards [hm'.quasiMeasurePreserving.ae hy] with ρ hh
  exact observed.mp hh.2

end
end KPZ.RealMotion
