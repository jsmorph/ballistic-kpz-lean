module

public import KPZ.AiryOne.Flat
public import KPZ.AiryOne.Height
public import KPZ.FlatProfile.Intrinsic

@[expose] public section

namespace KPZ.AiryOne

open KPZDirectedLandscape MeasureTheory Filter Topology
open Profiles Intrinsic Geodesics
noncomputable section

variable {Q : FieldLaw} {m : ℕ}

def Law (μ : LineLaw) : Prop :=
  ∀ ⦃r : ℕ⦄ (ξ : Fin r → ℝ), StrictMono ξ → ∀ b : Fin r → ℝ,
    (μ : Measure Line).real {f | ∀ i, f (ξ i) ≤ b i} = cdf ξ b

theorem Law.unique {μ ν : LineLaw} (hμ : Law μ) (hν : Law ν) : μ = ν :=
  cdf_ext fun ξ hξ b => (hμ ξ hξ b).trans (hν ξ hξ b).symm

def normalize := Profiles.dilation (cubeScale 2)⁻¹ (cubeScale 2 ^ 2)

def rescale := Profiles.dilation (cubeScale 2) ((cubeScale 2 ^ 2)⁻¹)

theorem rescale_normalize (f : Line) : rescale (normalize f) = f := by
  have hc := (cubeScale_pos (t := 2) (by norm_num)).ne'
  ext x
  simp only [rescale,normalize,dilation_apply,mul_inv_cancel_left₀ (pow_ne_zero 2 hc),
    mul_inv_cancel_left₀ hc]

theorem flat_cdf (hg : ∀ᵐ F ∂(Q : Measure Passage), localized unitTime (0,F))
    (hl : IsDLLaw Q) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    (Q : Measure Passage).real {F | ∀ i, Transition.output unitTime 0 F (ξ i) ≤ b i} =
      cdf (fun i => ξ i / cubeScale 2 ^ 2) (fun i => b i / cubeScale 2) :=
  tendsto_nhds_unique (flat_limit_of_localized hg hl ξ b hξ)
    (grid_limit (cubeScale_pos (by norm_num)) (by rw [cubeScale_cube]; norm_num) ξ b hξ)

theorem normalized_law (hg : ∀ᵐ F ∂(Q : Measure Passage), localized unitTime (0,F))
    (hl : IsDLLaw Q) :
    Law (Q.map (normalize ∘ Transition.output unitTime 0)) := by
  intro r ξ hξ b
  have hc := cubeScale_pos (t := 2) (by norm_num)
  have hm : MeasurePreserving (normalize ∘ Transition.output unitTime 0)
      (Q : Measure Passage) (Q.map (normalize ∘ Transition.output unitTime 0)) :=
    ⟨(continuous_dilation _ _).measurable.comp (Transition.measurable_output _ _),rfl⟩
  have hξ' : StrictMono (fun i => cubeScale 2 ^ 2 * ξ i) :=
    fun _ _ hij => mul_lt_mul_of_pos_left (hξ hij) (sq_pos_of_pos hc)
  have h := flat_cdf hg hl _ (fun i => cubeScale 2 * b i) hξ'
  simp only [mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne'),mul_div_cancel_left₀ _ hc.ne'] at h
  rw [← hm.measureReal_preimage (measurable_cdf_event ξ b).nullMeasurableSet,← h]
  congr 1
  ext F
  exact forall_congr' fun _ => inv_mul_le_iff₀ hc

theorem existsUnique : ∃! μ, Law μ := by
  obtain ⟨φ,Q,hφ,hp,hl⟩ := Transition.compactness (k := id) tendsto_id
  have he := normalized_law (FlatProfile.localized_intrinsic (k := φ) hφ.tendsto_atTop hp) hl
  exact ⟨_,he,fun _ h => h.unique he⟩

def law : LineLaw := existsUnique.exists.choose

theorem law_cdf : Law law := existsUnique.exists.choose_spec

theorem flat_law (hg : ∀ᵐ F ∂(Q : Measure Passage), localized unitTime (0,F))
    (hl : IsDLLaw Q) : Q.map (Transition.output unitTime 0) = law.map rescale := by
  rw [← (normalized_law hg hl).unique law_cdf]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (show Measurable rescale from (continuous_dilation _ _).measurable)
    (show Measurable (normalize ∘ Transition.output unitTime 0) from
      (continuous_dilation _ _).measurable.comp (Transition.measurable_output _ _))]
  simp only [Function.comp_def,rescale_normalize]

end
end KPZ.AiryOne
