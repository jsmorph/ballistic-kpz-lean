module

public import KPZ.Response.AdditionTest

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open scoped ENNReal

namespace Addition

variable {S : Set Tile} {A E T G : Set Input} {C : ℝ≥0∞}

private theorem passes_ennreal (d : Addition S A) {y : Input} (h : y ∈ d.passes G) :
    1 ≤ 2 * noiseLaw {z | d.act (y,z) ∈ G} := by
  apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top (by finiteness)).mp
  rw [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  change 1/2 ≤ (noiseLaw {z | d.act (y,z) ∈ G}).toReal at h
  linarith

/-- A successful local change transfers the integral on a counted
event to its output event, with the loss from the density and the test. -/
theorem charge (d : Addition S A) (hC : (law.prod noiseLaw).map d.act ≤ C • law)
    (hG : MeasurableSet G) (hE : MeasurableSet E) (hT : MeasurableSet T)
    (hp : E ⊆ d.passes G) (f g : Input → ℝ≥0∞) (hg : Measurable g)
    (h : ∀ᵐ p ∂law.prod noiseLaw, p.1 ∈ E → d.act p ∈ G →
      d.act p ∈ T ∧ f p.1 ≤ g (d.act p)) :
    (∫⁻ y in E, f y ∂law) ≤ 2*C * ∫⁻ y in T, g y ∂law := by
  have hm : Measurable (T.indicator g) := hg.indicator hT
  have he : ∀ᵐ y ∂law, E.indicator f y ≤
      2 * ∫⁻ z, T.indicator g (d.act (y,z)) ∂noiseLaw := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy
    by_cases h₁ : y ∈ E
    swap
    · rw [Set.indicator_of_notMem h₁]
      exact zero_le
    rw [Set.indicator_of_mem h₁]
    let R := {z | d.act (y,z) ∈ G}
    have hr : MeasurableSet R := (hG.preimage d.measurable).preimage measurable_prodMk_left
    calc
      f y ≤ 2 * (f y * noiseLaw R) := by
        have hs : 1 ≤ 2 * noiseLaw R := d.passes_ennreal (hp h₁)
        rw [mul_left_comm]
        exact le_mul_of_one_le_right zero_le hs
      _ ≤ _ := by
        rw [← lintegral_indicator_const hr]
        refine mul_le_mul_right ?_ _
        refine lintegral_mono_ae ?_
        filter_upwards [hy] with z hz
        by_cases h₂ : z ∈ R
        · obtain ⟨ht,he⟩ := hz h₁ h₂
          rw [Set.indicator_of_mem h₂,Set.indicator_of_mem ht]
          exact he
        rw [Set.indicator_of_notMem h₂]
        exact zero_le
  rw [← lintegral_indicator hE,← lintegral_indicator hT,mul_assoc]
  refine (lintegral_mono_ae he).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_prod (fun p => T.indicator g (d.act p)) (hm.comp d.measurable).aemeasurable,
    ← lintegral_map hm d.measurable]
  have hi := lintegral_mono' hC (le_refl (T.indicator g))
  rw [lintegral_smul_measure,smul_eq_mul] at hi
  exact mul_le_mul_right hi _

end Addition

end Coordinates

end Response

end
end KPZ
