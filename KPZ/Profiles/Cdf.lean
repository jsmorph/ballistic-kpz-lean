module

public import KPZ.Flat.Determine
public import KPZ.Brownian.Boxes

@[expose] public section

namespace KPZ.Profiles

open MeasureTheory Flat Set

theorem measurable_cdf_event {r : ℕ} (ξ b : Fin r → ℝ) :
    MeasurableSet {f : Line | ∀ i, f (ξ i) ≤ b i} := by
  have hm : Measurable (fun (f : Line) i => f (ξ i)) :=
    Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  exact hm (measurableSet_Iic (a := b))

theorem cdf_ext {μ ν : LineLaw}
    (h : ∀ {r : ℕ} (ξ : Fin r → ℝ), StrictMono ξ → ∀ b : Fin r → ℝ,
      (μ : Measure Line).real {f | ∀ i, f (ξ i) ≤ b i} =
      (ν : Measure Line).real {f | ∀ i, f (ξ i) ≤ b i}) : μ = ν := by
  apply Subtype.ext
  change (μ : Measure Line) = (ν : Measure Line)
  apply determine readLine_embedding
  intro s L
  rw [← dual_test readLine_embedding.measurable, ← dual_test readLine_embedding.measurable]
  congr 1
  apply Brownian.boxes_ext
  intro v
  have hm : Measurable (fun f => s.restrict (readLine f)) :=
    (Finset.measurable_restrict s).comp readLine_embedding.measurable
  rw [Measure.map_apply hm measurableSet_Iic, Measure.map_apply hm measurableSet_Iic]
  let e := s.orderIsoOfFin rfl
  let ξ := fun i => ((e i).val : ℝ)
  have hs : StrictMono ξ := fun i j hij => Rat.cast_lt.mpr (e.strictMono hij)
  have he : (fun f => s.restrict (readLine f)) ⁻¹' Iic v =
      {f : Line | ∀ i, f (ξ i) ≤ v (e i)} := by
    ext f
    exact e.surjective.forall (p := fun i => f i.val ≤ v i)
  rw [he]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h ξ hs (fun i => v (e i)))

end KPZ.Profiles
