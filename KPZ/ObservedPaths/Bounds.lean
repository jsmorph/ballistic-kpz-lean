module

public import KPZ.ObservedPaths.Detections

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

theorem pass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] [Countable ι]
    {A B : Set X} (E F : ι → Set X) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hf : ∀ i, MeasurableSet (F i)) (h : ∀ i, μ (E i) ≤ c * μ (F i))
    (ha : ∀ᵐ x ∂μ, x ∈ A → ∀ᶠ i in atTop, x ∈ E i)
    (hb : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, x ∈ F i → x ∈ B) :
    μ A ≤ c * μ B := by
  let e (i : ι) := ⋂ j ≥ i, E j
  let f (i : ι) := ⋃ j ≥ i, F j
  have he : Monotone e := fun _ _ hij _ hx => Set.mem_iInter₂.mpr fun _ h' =>
    Set.mem_iInter₂.mp hx _ (hij.trans h')
  have hg : Antitone f := fun _ _ hij => Set.iUnion_subset fun i =>
    Set.iUnion_subset fun hi _ hx => Set.mem_iUnion₂.mpr ⟨i,hij.trans hi,hx⟩
  have hs : ∀ i, NullMeasurableSet (f i) μ := fun _ =>
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hf j).nullMeasurableSet
  have hu : μ A ≤ μ (⋃ i, e i) := by
    apply measure_mono_ae
    filter_upwards [ha] with x hx hA
    obtain ⟨i,hi⟩ := eventually_atTop.mp (hx hA)
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iInter₂.mpr hi⟩
  have hv : μ (⋂ i, f i) ≤ μ B := by
    apply measure_mono_ae
    filter_upwards [hb] with x hx hF
    obtain ⟨i,hi⟩ := eventually_atTop.mp hx
    obtain ⟨j,hj,hx'⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hF i)
    exact hi j hj hx'
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine hu.trans (le_trans ?_ (mul_le_mul_right hv c))
  apply le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop he)
    (ENNReal.Tendsto.const_mul (tendsto_measure_iInter_atTop hs hg
      ⟨i,measure_ne_top μ _⟩) (Or.inr hc))
  exact Eventually.of_forall fun j => (measure_mono (Set.iInter₂_subset j le_rfl)).trans
    ((h j).trans (mul_le_mul_right (measure_mono (show F j ⊆ f j from
      fun _ hx => Set.mem_iUnion₂.mpr ⟨j,le_rfl,hx⟩)) c))

end
end KPZ.ObservedPaths
