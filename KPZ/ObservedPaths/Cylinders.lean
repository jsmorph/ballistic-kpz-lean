module

public import KPZ.ObservedPaths.Bounds

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

variable {G F : Finset (Cut N)} {L : (G → ℤ) → ℕ → Prop}

theorem cylinders (J : Prices) (F : Finset (Cut N)) (H : Set (F → Mark))
    (hL : ∀ z, Monotone (L z)) :
    process {ξ | Avoiding J G L ξ ∧ (fun i : F => record J N ξ i.val) ∈ H} ≤
      process {ξ | Ordinary G L ξ} * process {ξ | (fun i : F => record J N ξ i.val) ∈ H} := by
  obtain ⟨g⟩ := grid F G
  let E (B : Box) := pieces g.v B ⁻¹' {R | Joint J B (g.accepts H) (g.asks L) R}
  let K (B : Box) := pieces g.v B ⁻¹' {R | Known J (g.accepts H) R}
  apply pass process E K (measure_ne_top _ _)
  · exact fun B => (Set.to_countable _).measurableSet.preimage (pieces_law g.mono B).measurable
  · intro B
    have hp := (pieces_law g.mono B)
    have ho : process (pieces g.v B ⁻¹' {R | Possible B (g.asks L) R}) ≤
        process {ξ | Ordinary G L ξ} := by
      apply measure_mono_ae
      filter_upwards [g.exact_ae] with ξ he hu
      exact he.ordinary hu
    refine le_trans ?_ (mul_le_mul_left ho (process (K B)))
    unfold E K
    rw [hp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
      hp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
      hp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
    exact finite J B (spans g.v) _ (fun _ => hL _)
  · filter_upwards [g.exact_ae] with ξ he hh
    exact he.joint hh.1 hh.2
  filter_upwards [g.exact_ae] with ξ he
  exact he.known J H

end
end KPZ.ObservedPaths
