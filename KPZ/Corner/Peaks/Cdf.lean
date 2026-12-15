module

public import KPZ.Corner.Peaks.Event
public import KPZ.Corner.Peaks.Moving
public import KPZ.Corner.Limits
public import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf
public import KPZDirectedLandscape.KPZFixedPoint.Threshold.Continuity

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace Peaks

open KPZDirectedLandscape.TASEP

open Reference (field Environment)
open ReferenceCompact KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

variable {k r : ℕ} [NeZero r] {κ : ℕ → ℕ} {Q : FieldLaw} {γ : ProbabilityMeasure Draw}

theorem packed_event (h : PackedWedge k) (t : Positive) (ξ : Fin r → ℝ)
    (hξ : StrictMono ξ) (b : Fin r → ℝ) :
    ∀ᶠ n in atTop, packedCdf h (mesh n) t ξ b =
      field.real {z | ∀ j, value h t (ξ j) (b j) n z ≤ b j} := by
  have he := mesh_tendsto.eventually (packed_labels_eventually h t ξ b hξ.injective)
  filter_upwards [he,eventually_all.mpr (fun j => comparable h t (ξ j) (b j) 0),
    eventually_gt_atTop 0] with n hn hc hp
  obtain ⟨l,hl⟩ := hn
  have ht (j) : (target h (mesh n) t (ξ j) (b j)).2 < count h (mesh n) := by
    simp only [target,← hl j,add_sub_cancel_right,Int.toNat_natCast]
    exact (l j).isLt
  rw [packed_between h (mesh n) t ξ b (fun j => by rw [← hl j]; omega) ht
    (fun j => ⟨0,hc j⟩)]
  simp only [value_le _ _ _ _ hp]

theorem cdf (hg : Joint κ Q γ) (h : FiniteWedge) (t : Positive) (ξ : Fin r → ℝ)
    (hξ : StrictMono ξ) (b : Fin r → ℝ) :
    (Q : Measure Field).real {F | ∀ j, output (packedWedge h) t
      (ξ j - h.sites.max' h.nonempty) F ≤ b j} = mqrCdf h t ξ hξ b := by
  let y := fun j => ξ j - h.sites.max' h.nonempty
  let g := packedWedge h
  have hy : StrictMono y := fun _ _ hij => sub_lt_sub_right (hξ hij) _
  have hm : MeasurableSet {F : Field | ∀ j, output g t (y j) F ≤ b j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (continuous_output _ _ _).measurable
      measurable_const
  rw [← hg.landscape.measureReal_preimage hm.nullMeasurableSet]
  let X := fun j (w : Draw) => output g t (y j) w.2
  let Y := fun (b : Fin r → ℝ) n j (w : Draw) => value g t (y j) (b j) (κ n) (w.1 (κ n))
  refine cdf_limit (P := (γ : Measure Draw)) (X := X) (Y := Y) (d := fun b _ => b)
    (continuous_mqrCdf_thresholds h t ξ hξ)
    (fun j => (continuous_output _ _ _).measurable.comp measurable_snd)
    (fun b n j => (continuous_value _ _ _ _ _).measurable.comp (hg.lattice _).measurable)
    (fun b j => moving_value g t (y j) (b j) hg)
    (fun _ _ => tendsto_const_nhds) ?_ b
  intro b
  have ht := ((tendsto_packedCdf_mqrCdf h t ξ hξ b).comp mesh_tendsto).congr'
    (packed_event g t y hy b)
  apply (ht.comp hg.diverges).congr
  intro n
  have he : MeasurableSet {z : Environment | ∀ j, value g t (y j) (b j) (κ n) z ≤ b j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (continuous_value _ _ _ _ _).measurable
      measurable_const
  exact ((hg.lattice _).measureReal_preimage he.nullMeasurableSet).symm

end Peaks

end
end KPZ.Corner
