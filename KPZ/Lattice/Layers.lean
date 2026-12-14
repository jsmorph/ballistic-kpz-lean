module

public import KPZ.Lattice.Maximum
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory Penalty Real Set
open scoped Classical
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {S : Finset Point} {z : Point} {L : ℕ} {p : ℝ → ℝ}

def above (Z : Point → Ω → ℝ) (u : ℝ) (y : Point) := {ω | u < Z y ω}

def levels (S z L) (Z : Point → Ω → ℝ) (v : ℝ × Ω) :=
  tally S z L (above Z v.1) v.2

theorem measurable_levels (hZ : ∀ y ∈ S, Measurable (Z y)) :
    Measurable (levels S z L Z) := by
  let E (y : Point) := {v : ℝ × Ω | v.1 < Z y v.2}
  have hm (y : Point) (hy : y ∈ S) : MeasurableSet (E y) :=
    measurableSet_lt measurable_fst ((hZ y hy).comp measurable_snd)
  have he : levels S z L Z = tally S z L E := by
    funext v
    simp [levels,tally,Set.indicator,selected,above,E]
  rw [he]
  exact measurable_tally hm

omit [MeasurableSpace Ω] in
theorem levels_nonneg (v : ℝ × Ω) : 0 ≤ levels S z L Z v := tally_nonneg v.2

omit [MeasurableSpace Ω] in
theorem tour_layer_bound {T : Finset Point} (h : Tour z L T) (ht : T ⊆ S)
    (ω : Ω) (hi : IntegrableOn (fun u => levels S z L Z (u,ω)) (Ioi 0)) :
    ∑ y ∈ T, Z y ω ≤ ∫ u in Ioi (0:ℝ), levels S z L Z (u,ω) := by
  let F (y : Point) := (Iio (Z y ω)).indicator (1 : ℝ → ℝ)
  have hF (y : Point) : IntegrableOn (F y) (Ioi 0) := by
    unfold F
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio,inter_comm,Ioi_inter_Iio]
    exact integrableOn_const (by rw [volume_Ioo]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∑ y ∈ T, ∫ u in Ioi 0, F y u := by
      apply Finset.sum_le_sum
      intro y _
      unfold F
      rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
      change _ ≤ ∫ _ in Ioo 0 (Z y ω), (1:ℝ)
      rw [setIntegral_const,volume_real_Ioo,smul_eq_mul,mul_one,sub_zero]
      exact le_max_left _ _
    _ ≤ _ := by
      rw [← integral_finsetSum _ (f := F) (fun y _ => hF y)]
      apply integral_mono (integrable_finsetSum _ (fun y _ => hF y)) hi
      intro u
      apply le_trans _ (h.le_tally ht (above Z u) ω)
      apply Finset.sum_le_sum
      intro y _
      by_cases hu : u < Z y ω <;> simp [above,F,Set.indicator,hu]

theorem levels_integral (hZ : ∀ y ∈ S, Measurable (Z y)) (hp : ∀ u > 0, 0 ≤ p u)
    (hj : ∀ u > 0, ∀ T ⊆ S, μ.real (⋂ y ∈ T, above Z u y) ≤ (p u)^T.card)
    (hi : IntegrableOn (fun u => √(p u)) (Ioi 0)) (z L) :
    Integrable (levels S z L Z) ((volume.restrict (Ioi 0)).prod μ) ∧
      ∫ u in Ioi (0:ℝ), ∫ ω, levels S z L Z (u,ω) ∂μ ≤
        12*(L+1)*∫ u in Ioi (0:ℝ), √(p u) := by
  have hm := (measurable_levels (z := z) (L := L) hZ).stronglyMeasurable
  have ha (u : ℝ) (y : Point) (hy : y ∈ S) : MeasurableSet (above Z u y) :=
    measurableSet_lt measurable_const (hZ y hy)
  have hf : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      (∫ ω, levels S z L Z (u,ω) ∂μ) ≤ 12*(L+1)*√(p u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact tally_bound (hp u hu) (ha u) (hj u hu) z L
  have hn : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ ∫ ω, levels S z L Z (u,ω) ∂μ :=
    Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => levels_nonneg _
  have H := hi.integrable.const_mul (12*(L+1))
  have hb : Integrable (fun u => ∫ ω, levels S z L Z (u,ω) ∂μ) (volume.restrict (Ioi 0)) :=
    H.mono_nonneg (StronglyMeasurable.integral_prod_right
      (f := fun u ω => levels S z L Z (u,ω)) hm).aestronglyMeasurable hn hf
  refine ⟨(integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩,?_⟩
  · refine Filter.Eventually.of_forall fun u => ?_
    simp only [levels]
    exact integrable_tally (μ := μ) (z := z) (L := L) (ha u)
  · simp only [Real.norm_eq_abs,abs_of_nonneg (levels_nonneg _)]
    exact hb
  · rw [← integral_const_mul]
    exact integral_mono_ae hb H hf

theorem sparse_maximum (hZ : ∀ y ∈ S, Measurable (Z y)) (hp : ∀ u > 0, 0 ≤ p u)
    (hj : ∀ u > 0, ∀ T ⊆ S, μ.real (⋂ y ∈ T, above Z u y) ≤ (p u)^T.card)
    (hi : IntegrableOn (fun u => √(p u)) (Ioi 0)) (z L) :
    Integrable (fun ω => maximum S z L (fun y => Z y ω)) μ ∧
      (∫ ω, maximum S z L (fun y => Z y ω) ∂μ) ≤ 12*(L+1)*∫ u in Ioi (0:ℝ), √(p u) := by
  obtain ⟨hI,hb⟩ := levels_integral hZ hp hj hi z L
  have h : ∀ᵐ ω ∂μ, maximum S z L (fun y => Z y ω) ≤ ∫ u in Ioi (0:ℝ), levels S z L Z (u,ω) := by
    filter_upwards [hI.prod_left_ae] with ω hω
    exact maximum_le fun T ht h => tour_layer_bound h ht ω hω
  have H := hI.integral_prod_right.mono_nonneg (measurable_maximum hZ z L).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => maximum_nonneg _ _ _ _) h
  refine ⟨H,(integral_mono_ae H hI.integral_prod_right h).trans ?_⟩
  rw [← integral_integral_swap (f := fun u ω => levels S z L Z (u,ω)) hI]
  exact hb

end
end KPZ.Lattice
