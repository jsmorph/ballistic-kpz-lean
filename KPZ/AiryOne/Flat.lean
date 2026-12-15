module

public import KPZ.AiryOne.Reflection.Grid
public import KPZ.Transition.Wedges
public import KPZ.Profiles.Cdf
public import Mathlib.MeasureTheory.Integral.Indicator
public import KPZDirectedLandscape.Fredholm.Thresholds.Measure

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Profiles Intrinsic

variable {m : ℕ} {Q : FieldLaw} {σ : LineLaw} {τ : Time} {F : Passage}

theorem mqr_empty (h : FiniteWedge) (τ : Time) (ξ b : Fin 0 → ℝ) (hξ : StrictMono ξ) :
    mqrCdf h τ ξ hξ b = 1 := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  rw [mqrCdf,tsum_eq_single 0]
  · simp [fredholmMinor,Matrix.det_isEmpty,fredholmMinorMeasure,Measure.real_def]
  intro k hk
  let : IsEmpty (Fin k → Fin 0 × ℝ) := ⟨fun z => Fin.elim0 (z ⟨0,Nat.pos_of_ne_zero hk⟩).1⟩
  rw [Measure.eq_zero_of_isEmpty (fredholmMinorMeasure b k),integral_zero_measure,mul_zero]

theorem wedge_cdf (hl : IsDLLaw Q) (h : FiniteWedge) (τ : Time) (ξ b : Fin m → ℝ)
    (hξ : StrictMono ξ) :
    mqrCdf h τ ξ hξ b =
      (Q : Measure Passage).real {F | ∀ i,
        Transition.wedgeLine 0 τ.val τ.property h F (ξ i) ≤ b i} := by
  rcases Nat.eq_zero_or_pos m with h₀|h₀
  · subst m
    rw [mqr_empty]
    simp
  have he := hl.2.2 0 τ.val τ.property h ⟨m,h₀⟩ ξ hξ b
  rw [show (⟨τ.val-0,sub_pos.mpr τ.property⟩ : Time) = τ from Subtype.ext (sub_zero _)] at he
  exact he.symm

theorem grid_le (n : ℕ) (F : Passage) (τ : Time) (y v : ℝ) :
    Transition.wedgeLine 0 τ.val τ.property (Reflection.flat n) F y ≤ v ↔
      ∀ x ∈ (Reflection.flat n).sites, offer τ (0,F) y x ≤ v := by
  change evolveWedge F _ _ _ _ y ≤ v ↔ _
  rw [evolveWedge,Finset.sup'_le_iff]
  constructor
  · intro h x hx
    exact h ⟨x,hx⟩ (Finset.mem_attach _ _)
  exact fun h x _ => h x.val x.property

theorem eventually_grid (h : localized τ (0,F)) (y v : ℝ) :
    ∀ᶠ n in atTop, Transition.wedgeLine 0 τ.val τ.property (Reflection.flat n) F y ≤ v ↔
      Transition.output τ 0 F y ≤ v := by
  obtain ⟨⟨x,hx⟩,hs⟩ := h.maximizes y
  by_cases hv : Transition.output τ 0 F y ≤ v
  · exact Eventually.of_forall fun n => iff_of_true
      ((grid_le n F τ y v).mpr fun x _ => (hs (mem_range_self x)).trans hv) hv
  obtain ⟨w,hw,hmem⟩ := Reflection.dense x
  have hc : Continuous (offer τ (0,F) y) := by fun_prop
  have ht := (hc.continuousAt.tendsto.comp hw).eventually_const_lt
    (show v < offer τ (0,F) y x by rw [hx];exact not_le.mp hv)
  filter_upwards [hmem,ht] with n hn he
  exact iff_of_false (fun h' => he.not_ge ((grid_le n F τ y v).mp h' _ hn)) hv

theorem flat_limit_of_localized (hg : ∀ᵐ F ∂(Q : Measure Passage), localized τ (0,F))
    (hl : IsDLLaw Q) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    Tendsto (fun n => mqrCdf (Reflection.flat n) τ ξ hξ b) atTop
      (𝓝 ((Q : Measure Passage).real {F | ∀ i, Transition.output τ 0 F (ξ i) ≤ b i})) := by
  let S (n : ℕ) := {F | ∀ i,
    Transition.wedgeLine 0 τ.val τ.property (Reflection.flat n) F (ξ i) ≤ b i}
  let A := {F | ∀ i, Transition.output τ 0 F (ξ i) ≤ b i}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    Transition.measurable_wedgeLine _ _ _ _ (measurable_cdf_event ξ b)
  have ha : MeasurableSet A := Transition.measurable_output _ _ (measurable_cdf_event ξ b)
  have he : Tendsto (fun n => (Q : Measure Passage) (S n)) atTop (𝓝 ((Q : Measure Passage) A)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop ha hs
    filter_upwards [hg] with F hF
    filter_upwards [eventually_all.mpr (fun i => eventually_grid hF (ξ i) (b i))] with n hn
    exact forall_congr' hn
  exact Tendsto.congr (fun n => (wedge_cdf hl _ τ ξ b hξ).symm)
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he)

theorem flat_limit (hn : Drift.Normalized σ Q) (hl : IsDLLaw Q) (ξ b : Fin m → ℝ)
    (hξ : StrictMono ξ) :
    Tendsto (fun n => mqrCdf (Reflection.flat n) ⟨1,zero_lt_one⟩ ξ hξ b) atTop
      (𝓝 ((Q : Measure Passage).real {F | ∀ i, Transition.output unitTime 0 F (ξ i) ≤ b i})) :=
  flat_limit_of_localized ((Flat.good_ae hn).mono fun _ h => h unitTime 0 sublinear_zero)
    hl ξ b hξ

end
end KPZ.AiryOne
