/-
Copyright 2026 Scott Armstrong.  Licensed under Apache-2.0.
Adapted from KPZ-directed-landscape.
https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/KPZFixedPoint/SingleWedge/OffSite.lean
https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/9facc8a2301391f391fdee6c0897e3b1c270164c/lean/KPZDirectedLandscape/Frozen/Defs/MqrCdf.lean
The Fredholm series uses the extended Airy kernel.  Each observation site
has its own height shift, which transports both the series and its absolute bound.
-/
module

public import KPZ.AiryTwo.Kernel
public import KPZDirectedLandscape.KPZFixedPoint.Domains.Admissibility
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace KPZ.AiryTwo

open MeasureTheory KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

variable {m : ℕ}

noncomputable def cdf (ξ b : Fin m → ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) *
    ∫ z, fredholmMinor (kernel ξ) z ∂fredholmMinorMeasure b k

private theorem shift_preserving (ξ b : Fin m → ℝ) :
    MeasurePreserving (shift ξ) (fredholmMeasure fun i => b i - (ξ i)^2) (fredholmMeasure b) := by
  have h : MeasurePreserving (shift ξ)
      ((Measure.count : Measure (Fin m)).prod volume) (Measure.count.prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun i x => x + (ξ i)^2)
      (measurable_snd.add ((measurable_of_countable fun i => (ξ i)^2).comp measurable_fst))
      (ae_of_all _ fun i => (measurePreserving_add_right volume ((ξ i)^2)).map_eq)
  have he : shift ξ ⁻¹' {u : Fin m × ℝ | b u.1 < u.2} =
      {u | b u.1 - (ξ u.1)^2 < u.2} := by
    ext u
    exact sub_lt_iff_lt_add.symm
  unfold fredholmMeasure
  rw [← he]
  exact h.restrict_preimage (measurableSet_lt
    ((measurable_of_countable b).comp measurable_fst) measurable_snd)

private theorem tuples (ξ b : Fin m → ℝ) (k : ℕ) :
    let f := fun z : Fin k → Fin m × ℝ => fun i => shift ξ (z i)
    MeasurePreserving f (fredholmMinorMeasure (fun i => b i - (ξ i)^2) k)
      (fredholmMinorMeasure b k) ∧ MeasurableEmbedding f := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  have h : MeasurePreserving (fun z : Fin k → Fin m × ℝ => fun i => shift ξ (z i))
      (fredholmMinorMeasure (fun i => b i - (ξ i)^2) k) (fredholmMinorMeasure b k) :=
    measurePreserving_pi _ _ (fun _ => shift_preserving ξ b)
  refine ⟨h, h.measurable.measurableEmbedding ?_⟩
  intro z w he
  funext i
  have hi : shift ξ (z i) = shift ξ (w i) := congrFun he i
  have h₁ := congrArg Prod.fst hi
  have h₂ := congrArg Prod.snd hi
  simp only [shift] at h₁ h₂
  rw [h₁] at h₂
  exact Prod.ext h₁ (add_right_cancel h₂)

theorem isAdmissible (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
    Fredholm.IsAdmissible (fredholmMeasure b) (kernel ξ) := by
  let : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
  let a := fun i => b i - (ξ i)^2
  let : SigmaFinite (fredholmMeasure a) := Fredholm.sigmaFinite_fredholmMeasure a
  have hc := isAdmissible_mqrExtendedKernel (singleWedge 0 0) ⟨1,zero_lt_one⟩ ξ hξ a
  rw [conjugation ξ hξ] at hc
  have h := (Fredholm.isAdmissible_conjugate_iff (μ := fredholmMeasure a) _ _).mp hc
  constructor
  · intro k
    obtain ⟨hm, he⟩ := tuples ξ b k
    exact (hm.integrable_comp_emb he).mp (h.integrable_minor k)
  · refine h.summable_abs_integrals.congr (fun k => ?_)
    obtain ⟨hm, he⟩ := tuples ξ b k
    congr 1
    exact hm.integral_comp he (fun z => ‖Fredholm.minor (kernel ξ) z‖)

theorem cdf_eq (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    cdf ξ b = mqrCdf (singleWedge 0 0) ⟨1,zero_lt_one⟩ ξ hξ (fun i => b i - (ξ i)^2) := by
  unfold cdf mqrCdf
  rw [conjugation ξ hξ]
  apply tsum_congr
  intro k
  congr 1
  obtain ⟨hm, he⟩ := tuples ξ b k
  refine (hm.integral_comp he (fredholmMinor (kernel ξ))).symm.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun z => (Fredholm.minor_conjugate (weight ξ)
    (fun u v => kernel ξ (shift ξ u) (shift ξ v)) z).symm

end KPZ.AiryTwo
