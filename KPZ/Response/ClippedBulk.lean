module

public import KPZ.Response.IntegratedError

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks

namespace Experiment

open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {site : Ω → Site}
  {e : Experiment} {n N : ℝ≥0} {L δ : ℝ}

theorem site_lintegral (hl : MeasurePreserving site μ (siteLaw N))
    {F : ℤ → Slices → ℝ} (hm : ∀ z, Measurable (F z)) :
    ∫⁻ ω, ENNReal.ofReal (F (site ω).1 (site ω).2) ∂μ = weightMass N F := by
  have hm' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hm
  refine (hl.lintegral_comp hm'.ennreal_ofReal).trans ?_
  rw [siteLaw,lintegral_prod_symm _ hm'.ennreal_ofReal.aemeasurable,weightMass_eq N hm]
  simp only [lintegral_count,Function.uncurry_apply_pair]

theorem site_marked (hl : MeasurePreserving site μ (siteLaw N)) :
    ∀ᵐ ω ∂μ, Marked (site ω).2 :=
  hl.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (marked N))

theorem clipped_loss (hl : MeasurePreserving site μ (siteLaw N))
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hm : weightMass N (e.discarded n L) ≤ ENNReal.ofReal δ) :
    (∫ ω, e.discarded n L (site ω).1 (site ω).2 ∂μ) ≤ δ := by
  have hd : Measurable (Function.uncurry (e.discarded n L)) :=
    measurable_from_prod_countable_right (e.discarded_measurable _ _)
  have hn : 0 ≤ᵐ[μ] fun ω => e.discarded n L (site ω).1 (site ω).2 :=
    (site_marked hl).mono fun ω hω =>
      add_nonneg (sub_nonneg.mpr (e.clipX_le n hL hω _)) (sub_nonneg.mpr (e.clipY_le n _ _))
  rw [integral_eq_lintegral_of_nonneg_ae hn (hd.comp hl.measurable).aestronglyMeasurable,
    site_lintegral hl (e.discarded_measurable _ _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hδ)

def clippedBulk (hl : MeasurePreserving site μ (siteLaw N))
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hm : weightMass N (e.discarded n L) ≤ ENNReal.ofReal δ) :
    Bulk μ e N δ where
  site := site
  law := hl
  X ω := e.clipX n L (site ω).1 (site ω).2
  Y ω := e.clipY n (site ω).1 (site ω).2
  measurable_X := (show Measurable (Function.uncurry (e.clipX n L)) from
    measurable_from_prod_countable_right (e.clipX_measurable n L)).comp hl.measurable
  measurable_Y := (show Measurable (Function.uncurry (e.clipY n)) from
    measurable_from_prod_countable_right (e.clipY_measurable n)).comp hl.measurable
  X_nonneg _ := e.clipX_nonneg n hL _ _
  Y_nonneg _ := e.clipY_nonneg n _ _
  X_le := (site_marked hl).mono fun _ hp => e.clipX_le n hL hp _
  Y_le := ae_of_all _ fun _ => e.clipY_le n _ _
  lost := clipped_loss hl hL hδ hm

end Experiment

end Response

end
end KPZ
