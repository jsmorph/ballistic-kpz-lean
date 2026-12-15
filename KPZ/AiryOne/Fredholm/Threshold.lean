module

public import KPZ.AiryOne.Fredholm.Dilation
public import KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

open Fredholm

def sampled (b : Fin m → ℝ) (K : MatrixKernel m) (x y : ThresholdPoint b) := K x.val y.val

def unpack (b : Fin m → ℝ) (w : Fin k → ThresholdPoint b) := fun i => (w i).val

theorem tag_preserving (b : Fin m → ℝ) :
    MeasurePreserving Subtype.val (thresholdMeasure b) (fredholmMeasure b) :=
  ⟨measurable_subtype_coe,map_thresholdMeasure b⟩

theorem unpack_preserving (b : Fin m → ℝ) (k : ℕ) :
    MeasurePreserving (unpack b) (tupleMeasure (thresholdMeasure b) k) (fredholmMinorMeasure b k) ∧
      MeasurableEmbedding (unpack (k:=k) b) := by
  let : SigmaFinite (fredholmMeasure b) := sigmaFinite_fredholmMeasure b
  have h : MeasurePreserving (unpack b) (tupleMeasure (thresholdMeasure b) k)
      (fredholmMinorMeasure b k) := measurePreserving_pi _ _ (fun _ => tag_preserving b)
  have hr : Set.range (unpack (k:=k) b) = Set.pi univ (fun _ => thresholdSet b) := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩ i _
      exact (w i).property
    intro he
    exact ⟨fun i => ⟨z i,he i (mem_univ _)⟩,rfl⟩
  have hm : MeasurableSet (Set.range (unpack (k:=k) b)) := by
    rw [hr]
    exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_thresholdSet b
  let g (z : Set.range (unpack (k:=k) b)) (i : Fin k) : ThresholdPoint b :=
    ⟨z.val i,(hr ▸ z.property : z.val ∈ Set.pi univ (fun _ => thresholdSet b)) i (mem_univ _)⟩
  refine ⟨h,MeasurableEmbedding.of_measurable_inverse_on_range (g:=g) h.measurable hm ?_ ?_⟩
  · exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk
  exact fun _ => rfl

theorem transfer_admissible (b : Fin m → ℝ) (K : MatrixKernel m) :
    let : SigmaFinite (thresholdMeasure b) := sigmaFinite_thresholdMeasure b
    let : SigmaFinite (fredholmMeasure b) := sigmaFinite_fredholmMeasure b
    IsAdmissible (thresholdMeasure b) (sampled b K) → IsAdmissible (fredholmMeasure b) K := by
  intro _ _ h
  constructor
  · intro k
    obtain ⟨hm,he⟩ := unpack_preserving b k
    exact (hm.integrable_comp_emb he).mp (h.integrable_minor k)
  refine h.summable_abs_integrals.congr fun k => ?_
  obtain ⟨hm,he⟩ := unpack_preserving b k
  congr 1
  exact hm.integral_comp he (fun z => ‖minor K z‖)

theorem transfer_series (b : Fin m → ℝ) (K : MatrixKernel m)
    (d : ThresholdPoint b → ℝˣ) :
    let : SigmaFinite (thresholdMeasure b) := sigmaFinite_thresholdMeasure b
    ∀ h : IsAdmissible (thresholdMeasure b) (conjugate d (sampled b K)),
      detOneSub (μ:=thresholdMeasure b) ⟨_,h⟩ = series b K := by
  intro _ h
  apply tsum_congr
  intro k
  unfold term
  simp only [minor_conjugate]
  congr 1
  obtain ⟨hm,he⟩ := unpack_preserving b k
  exact hm.integral_comp he (fredholmMinor K)

theorem integrable_tail (b : Fin m → ℝ) :
    Integrable (fun w : ThresholdPoint b => Real.exp (-w.val.2)) (thresholdMeasure b) := by
  obtain ⟨r,hr⟩ := (Set.finite_range b).bddBelow
  have h : Integrable (fun w : Tag m => Real.exp (-w.2)) (fredholmMeasure b) := by
    have he : thresholdSet b ⊆ univ ×ˢ Ioi r :=
      fun w hw => ⟨mem_univ _,lt_of_le_of_lt (hr (mem_range_self w.1)) hw⟩
    have hi : Integrable (fun x : ℝ => Real.exp (-x)) (volume.restrict (Ioi r)) :=
      integrableOn_exp_neg_Ioi r
    have hp := hi.comp_snd (Measure.count : Measure (Fin m))
    apply hp.mono_measure
    rw [← Measure.restrict_univ (μ := (Measure.count : Measure (Fin m))),Measure.prod_restrict]
    exact Measure.restrict_mono he le_rfl
  exact (tag_preserving b).integrable_comp_of_integrable h

end
end KPZ.AiryOne
