module

public import KPZ.ClockPath.Reconstruct
public import KPZ.ClockPath.Uniqueness
public import Mathlib.Probability.IdentDistrib

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℤ → ℝ≥0 → Ω → ℕ}
  {F G : ℤ → ℝ → Ω → ℕ} {P : Measure Ω}

def Evolves (N : ℤ → ℝ≥0 → Ω → ℕ) (F : ℤ → ℝ → Ω → ℕ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, Follows (fun i t => N i t.toNNReal ω) (fun i t => F i t ω)

def solution (N : ℤ → ℝ≥0 → Ω → ℕ) (i : ℤ) (t : ℝ) (ω : Ω) :=
  H i t (reconstruct (sample N ω))

private theorem counts_eq (ξ : Timeline) :
    counts (histories ξ) = fun i t => count i t.toNNReal ξ := by
  funext i t
  rcases le_or_gt t 0 with ht|ht
  · simp [counts,histories,history_zero ht,Real.toNNReal_of_nonpos ht,empty]
  simp [counts,histories,count,Real.coe_toNNReal t ht.le]

def paths (F : ℤ → ℝ → Ω → ℕ) (ω : Ω) (i : ℤ) (t : ℝ) := F i t ω

private def heights (w : ℝ → Slice) (i : ℤ) (t : ℝ) := height i (w t)

private theorem measurable_heights : Measurable heights :=
  Measurable.of_eval fun i => Measurable.of_eval fun _ =>
    (measurable_height i).comp (measurable_pi_apply _)

namespace PoissonFamily

variable [IsProbabilityMeasure P] (h : PoissonFamily N P)
include h

theorem unique_solution_ae : ∀ᵐ ω ∂P, ∀ f : ℤ → ℝ → ℕ,
    Follows (fun i t => N i t.toNNReal ω) f ↔ f = paths (solution N) ω := by
  have hu := h.histories_ae (p := fun w => ∀ f : ℤ → ℝ → ℕ,
    Follows (counts w) f ↔ f = heights w) unique_ae
  filter_upwards [hu,h.reconstructs] with ω hw hn
  have he : counts (histories (reconstruct (sample N ω))) = fun i t => N i t.toNNReal ω := by
    rw [counts_eq]
    exact congrArg (fun x : Sample => fun i (t : ℝ) => x i t.toNNReal) hn
  rw [← he]
  exact hw

theorem solves : Evolves N (solution N) P := by
  filter_upwards [h.unique_solution_ae] with ω hω using (hω _).mpr rfl

theorem eq_solution (hf : Evolves N F P) : paths F =ᵐ[P] paths (solution N) := by
  filter_upwards [h.unique_solution_ae,hf] with ω hω hF using (hω _).mp hF

theorem unique (hf : Evolves N F P) (hg : Evolves N G P) :
    ∀ᵐ ω ∂P, ∀ i t, F i t ω = G i t ω := by
  filter_upwards [(h.eq_solution hf).trans (h.eq_solution hg).symm] with ω he i t
  exact congrFun (congrFun he i) t

theorem solution_law :
    MeasurePreserving (paths (solution N)) P (process.map (paths H)) := by
  have hp : MeasurePreserving heights (process.map histories) (process.map (paths H)) :=
    ⟨measurable_heights,Measure.map_map measurable_heights measurable_histories⟩
  exact hp.comp h.histories_law

theorem path_law (hf : Evolves N F P) : IdentDistrib (paths F) (paths H) P process where
  aemeasurable_fst := h.solution_law.measurable.aemeasurable.congr (h.eq_solution hf).symm
  aemeasurable_snd := (measurable_heights.comp measurable_histories).aemeasurable
  map_eq := (Measure.map_congr (h.eq_solution hf)).trans h.solution_law.map_eq

end PoissonFamily

end
end KPZ.ClockPath
