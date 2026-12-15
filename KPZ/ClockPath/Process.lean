module

public import KPZ.ClockPath.Counts
public import KPZ.ClockPath.Dynamics
public import KPZ.ClockPath.Simple
public import KPZ.Translation

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

def H (i : ℤ) (t : ℝ) (ξ : Timeline) := height i (history t ξ)

theorem measurable_H (i : ℤ) : Measurable (Function.uncurry (H i)) :=
  (measurable_height i).comp measurable_uncurry_history

@[simp] theorem H_zero (i : ℤ) (ξ : Timeline) : H i 0 ξ = 0 := by
  simp [H,history_zero le_rfl,empty,height,evolve]

theorem depth_ae : ∀ᵐ ξ ∂process, ∀ n : ℕ, ∀ i, FiniteDepth (reverse (history n ξ)) i := by
  refine ae_all_iff.mpr fun n => ?_
  have hp := ((reverse_clocks n).comp (history_law n)).quasiMeasurePreserving.ae
    (finite_depth n)
  simpa only [Function.comp_apply,NNReal.coe_natCast] using hp

theorem dynamics_ae : ∀ᵐ ξ ∂process, Dynamics (fun t => history t ξ) := by
  filter_upwards [regular_history,simple_ae history exact_history regular_history,
    depth_ae] with ξ hr hs hd
  exact dynamics hr hs hd

def view (i : ℤ) (t : ℝ≥0) (ξ : Timeline) := relabel (Equiv.addRight i) (history t ξ)

theorem view_law (i : ℤ) (t : ℝ≥0) : MeasurePreserving (view i t) process (clocks t) :=
  (relabel_clocks _ t).comp (history_law t)

theorem height_view (i : ℤ) (t : ℝ≥0) (ξ : Timeline) : height 0 (view i t ξ) = H i t ξ := by
  have he : reverse (view i t ξ) = relabel (Equiv.addRight i) (reverse (history t ξ)) := by
    funext B
    simp [view,reverse,relabel]
  simp only [H,height_reversal,Function.comp_apply,he,seed_shift,zero_add]

theorem height_law (i : ℤ) (t : ℝ≥0) :
    process.map (H i t) = (clocks t).map (height 0) := by
  rw [← (view_law i t).map_eq,Measure.map_map (measurable_height _) (view_law _ _).measurable]
  exact congrArg (Measure.map · process) (funext fun ξ => (height_view i t ξ).symm)

end
end KPZ.ClockPath
