module

public import KPZ.Transition.Wedges
public import KPZ.Profiles.Cdf

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift

noncomputable section

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {f : Line} {F : Passage} {m : ℕ}

def sample (f : Line) (n : ℕ) : FiniteWedge where
  sites := (Finset.range (n+1)).image (denseSeq ℝ)
  nonempty := (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).image _
  height x := f x

theorem sample_le (n : ℕ) (y b : ℝ) :
    wedgeLine 0 τ.val τ.property (sample f n) F y ≤ b ↔
      ∀ j ≤ n, offer τ (f,F) y (denseSeq ℝ j) ≤ b := by
  change evolveWedge F _ 0 τ.val τ.property y ≤ b ↔ _
  rw [evolveWedge,Finset.sup'_le_iff]
  constructor
  · intro h j hj
    exact h ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
      (Finset.mem_attach _ _)
  intro h x _
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp x.property
  change offer τ (f,F) y x.val ≤ _
  rw [← he]
  exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem sample_cdf (hl : ∀ᵐ F ∂(P : Measure Passage), localized τ (f,F))
    (ξ b : Fin m → ℝ) :
    Tendsto (fun n => (P : Measure Passage)
      {F | ∀ i, wedgeLine 0 τ.val τ.property (sample f n) F (ξ i) ≤ b i}) atTop
      (𝓝 ((P : Measure Passage) {F | ∀ i, output τ f F (ξ i) ≤ b i})) := by
  let S (n : ℕ) := {F | ∀ i, wedgeLine 0 τ.val τ.property (sample f n) F (ξ i) ≤ b i}
  have hm (n) : MeasurableSet (S n) :=
    measurable_wedgeLine _ _ _ _ (measurable_cdf_event ξ b)
  have ha : Antitone S := by
    intro n k hnk F hF i
    exact (sample_le _ _ _).mpr fun j hj => (sample_le _ _ _).mp (hF i) j (hj.trans hnk)
  have he : (⋂ n, S n) =ᵐ[(P : Measure Passage)] {F | ∀ i, output τ f F (ξ i) ≤ b i} := by
    filter_upwards [hl] with F hF
    simp only [S,mem_iInter,mem_ofPred_eq,sample_le]
    constructor
    · intro h i
      obtain ⟨x,hx⟩ := (hF.maximizes (ξ i)).1
      unfold output
      rw [← hx]
      exact (denseRange_denseSeq ℝ).induction_on
        (p := fun z => offer τ (f,F) (ξ i) z ≤ b i) x
        (isClosed_le (by fun_prop) continuous_const) (fun j => h j i j le_rfl)
    intro h n i j _
    exact ((hF.maximizes (ξ i)).2 (mem_range_self _)).trans (h i)
  rw [← measure_congr he]
  exact tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩

theorem Agreement.output (ha : Agreement σ P Q τ) (hp : Normalized σ P)
    (hq : Normalized σ Q) (hs : Flat.Growth σ) (f : Line)
    (hl : ∀ᵐ F ∂(P : Measure Passage), localized τ (f,F))
    (hr : ∀ᵐ F ∂(Q : Measure Passage), localized τ (f,F)) :
    IdentDistrib (Transition.output τ f) (Transition.output τ f) (P : Measure Passage) (Q : Measure Passage) := by
  have he : P.map (Transition.output τ f) = Q.map (Transition.output τ f) := by
    apply cdf_ext
    intro m ξ _ b
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,Measure.real_def,
      Measure.real_def,Measure.map_apply (measurable_output _ _) (measurable_cdf_event _ _),
      Measure.map_apply (measurable_output _ _) (measurable_cdf_event _ _)]
    apply congrArg ENNReal.toReal
    apply tendsto_nhds_unique_of_eventuallyEq (sample_cdf hl ξ b) (sample_cdf hr ξ b)
    exact Eventually.of_forall fun n =>
      (ha.wedge hp hq hs (sample f n)).measure_mem_eq (measurable_cdf_event ξ b)
  refine ⟨(measurable_output _ _).aemeasurable,(measurable_output _ _).aemeasurable,?_⟩
  exact congrArg ProbabilityMeasure.toMeasure he

end
end KPZ.Transition
