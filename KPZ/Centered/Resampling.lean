module

public import KPZ.Centered.Failure

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier Real

variable {n : ℕ} {s t : ℝ≥0} {y : ℤ} {C D E v H R M m : ℝ}

theorem Layout.integral (h : Layout n s t y C D v H R) {f : Slice → ℝ} (hf : Measurable f) :
    (∫ ω, f (slab 0 n ω) ∂grid s n) = ∫ ξ, f ξ ∂clocks t := by
  rw [← integral_map h.whole.measurable.aemeasurable hf.aestronglyMeasurable,h.whole.map_eq]

theorem Layout.resample {r K : ℝ} (h : Layout n s t y C D v H R) (hl : LowerBound s C v)
    (hr : 1 ≤ r) (hv : v ≤ reachRate (1/2)*t)
    (hu : (clocks t).real {ξ | H < |Q0 t 0 y ξ|} ≤ 5*exp (-v))
    (hp : (clocks s).real {ξ | ¬ EveryPair s D E ξ} ≤ K*D^r*exp (-v))
    (hM : 0 < M) (hb : (2*E)^2 * beta s * R ≤ M^2)
    (hm : 1 ≤ m) (hm' : 3*exp (-m) ≤ 1/2)
    (he : 32*n*(n*(37+K)*D^r*exp (-v)) ≤ exp (-m))
    (hf : MemLp (Q0 t 0 y) 2 (clocks t))
    (hw : 3*exp (-m)*(∫ ξ, Q0 t 0 y ξ ^ 2 ∂clocks t) ≤ M^2) :
    (clocks t).real {ξ | 80*m*M < |Q0 t 0 y ξ-B t y|} ≤ 3*exp (-m) := by
  let μ := grid s n
  let bad := {ω | ¬ Good n s t y C D E v H ω}
  let G := (toMeasurable μ bad)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable μ bad).compl
  have hg : ∀ ω ∈ G, Good n s t y C D E v H ω := by
    intro ω hω
    exact of_not_not fun h => hω (subset_toMeasurable μ bad h)
  have h₁ : 32*(Fintype.card (Fin n):ℝ)*μ.real Gᶜ ≤ exp (-m) := by
    rw [Fintype.card_fin,show Gᶜ = toMeasurable μ bad from compl_compl _,Measure.real,
      measure_toMeasurable]
    exact (mul_le_mul_of_nonneg_left (h.good hl hr hv hu hp) (by positivity)).trans he
  have h₂ := measurable_Q0 t 0 y
  have h₃ := h.integral (h₂.pow_const 2)
  have hh := (Good.budget h hb hg).exponential (fun _ => clocks s) hG hM
    (h₂.comp h.whole.measurable) (hf.comp_measurePreserving h.whole) hm hm' h₁
    ((congrArg (fun z => 3*exp (-m)*z) h₃).le.trans hw)
  have h₄ : (∫ ω, Q0 t 0 y (slab 0 n ω) ∂grid s n) = B t y := h.integral h₂
  change (grid s n).real {ω | 80*m*M < |Q0 t 0 y (slab 0 n ω)-
    (∫ ν, Q0 t 0 y (slab 0 n ν) ∂grid s n)|} ≤ 3*exp (-m) at hh
  rw [h₄] at hh
  have hs : MeasurableSet {ξ | 80*m*M < |Q0 t 0 y ξ-B t y|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (h₂.sub_const _))
  rw [← h.whole.measureReal_preimage hs.nullMeasurableSet]
  exact hh

end
end KPZ.Centered
