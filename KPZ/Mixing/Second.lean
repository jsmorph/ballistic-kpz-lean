module

public import KPZ.Mixing.Variation
public import KPZ.Response.FlatCoupling
public import KPZ.Fields.Moments

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Response Equilibrium Real

variable {ρ : ProbabilityMeasure Profile}

private theorem initial_two (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ NormBound (ρ : Measure Profile) (fun y => (pin y 1 : ℝ)) 2 C := by
  obtain ⟨C,hC,h⟩ :=
    profile_moments hρ angular_contraction Centered.tail beta_growth superlinear_loss 2 (by decide)
  obtain ⟨s,hs,hw⟩ := (h.and ((spatialWidth_tendsto beta_growth).eventually_ge_atTop 1)).exists
  exact ⟨C*beta s,mul_pos hC (beta_pos _),by simpa using hs 1 (by simpa using hw)⟩

theorem gap_two (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ i : ℤ,
      NormBound ((stationaryLaw ρ).prod (clocks s)) (gradientGap i) 2 (C*s) := by
  obtain ⟨A,hA,h⟩ := initial_two hρ
  obtain ⟨B,hB,hb⟩ := flatLevel_norm
  refine ⟨A+2*B,by positivity,fun s hs i => ?_⟩
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ := h.comp (hρ.stationary s)
  have h₂ (i) := ((hb s hs i).down (q := 2) (by norm_num)).comp (coupledFlat_law ρ s)
  have ht := (h₁.sub ((h₂ 1).sub (h₂ 0) (by norm_num)) (by norm_num)).mono
    (show A + (B*s+B*s) ≤ (A+2*B)*s by nlinarith)
  have hm := (realSlopes_law ρ).prod (MeasurePreserving.id (clocks s))
  have he : NormBound ((ρ : Measure Profile).prod (clocks s))
      (gradientGap 0 ∘ Prod.map realSlopes id) 2 ((A+2*B)*s) := by
    apply ht.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae s)] with p hp
    simp only [Function.comp_apply,Prod.map,id_eq,Pi.sub_apply,gradientGap,zero_add,
      evolved_pin hp,evolved_zero hp,advance,pin_gradient,Int.cast_sub,coupledFlat]
  have hh : NormBound ((stationaryLaw ρ).prod (clocks s))
      (gradientGap 0) 2 ((A+2*B)*s) := by
    have hf := (measurable_gradientGap 0).aestronglyMeasurable
      (μ := (stationaryLaw ρ).prod (clocks s))
    have he' := eLpNorm_comp_measurePreserving (p := 2) hf hm
    refine ⟨?_,?_⟩
    · rw [MemLp,← he']
      exact he.finite
    rw [← toReal_eLpNorm,← he',toReal_eLpNorm]
    exact he.bound
  exact (hh.comp ((stationaryLaw_translate hρ i).prod (relabel_clocks _ s))).congr
    (gradientGap_translate _ s i)

theorem variation_two (hρ : StationarySlopes ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ≥0, 1 ≤ s → ∀ ℓ : ℕ, (ℓ:ℝ) ≤ spatialWidth s →
      NormBound ((stationaryLaw ρ).prod (clocks s)) (gradientTotal ℓ) 2 (C*(s:ℝ)^2*beta s) ∧
      (∫ z, gradientTotal ℓ z ∂(stationaryLaw ρ).prod (clocks s)) =
        ℓ * ∫ z, |gradientGap 0 z| ∂(stationaryLaw ρ).prod (clocks s) := by
  obtain ⟨C,hC,h⟩ := gap_two hρ
  refine ⟨C,hC,fun s hs ℓ hℓ => ⟨?_,?_⟩⟩
  · apply (NormBound.finset_sum (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (fun i : ℕ => (h s hs i).abs) (Finset.range ℓ)).mono
    rw [Finset.card_range]
    calc
      _ ≤ (s:ℝ)*(C*s) := mul_le_mul_of_nonneg_right (hℓ.trans (spatialWidth_le _))
        (by positivity)
      _ = C*(s:ℝ)^2 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (beta_one_le _)
  simp_rw [gradientTotal_eq]
  rw [integral_finsetSum (Finset.range ℓ)
    (fun i _ => (h s hs i).abs.finite.integrable (by norm_num))]
  simp only [gradientGap_mean (stationaryLaw_translate hρ),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]

end
end KPZ.Mixing
