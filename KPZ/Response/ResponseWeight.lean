module

public import KPZ.Response.PriceChange
public import KPZ.Response.GapBounded
public import KPZ.Response.MergerWeight

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks

namespace Experiment

open scoped ENNReal

variable {e : Experiment κ}

theorem response_nonneg (he : e.Separated) (N : ℝ≥0) : 0 ≤ e.response N := by
  rw [← (e.priceChange_integral N).2]
  exact integral_nonneg_of_ae ((ordinary e).mono fun _ => priceChange_nonneg he N)

theorem density_integral (e : Experiment κ) {p : Slices} (h : Marked p) :
    ∫⁻ b, ∑' z, ENNReal.ofReal (e.density z b p) =
      ∑' z, ENNReal.ofReal (e.X z p) := by
  have hm (z : ℤ) : Measurable (fun b => e.density z b p) := by
    simpa only [Function.comp_def] using (e.density_measurable z).comp
      (show Measurable (fun b : ℝ => (b,p)) from measurable_id.prodMk measurable_const)
  rw [lintegral_tsum (f := fun z b => ENNReal.ofReal (e.density z b p))
    (fun z => (hm z).ennreal_ofReal.aemeasurable)]
  refine tsum_congr fun z => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (e.density_integrable h z)
    (Eventually.of_forall fun b => e.density_nonneg z b p)).symm

/-- The integrated response identity (plc-Xsum). -/
theorem response_sum (he : e.Separated) (N : ℝ≥0) :
    weightMass N e.X = ENNReal.ofReal (e.response N) := by
  obtain ⟨hi,hi'⟩ := e.priceChange_integral N
  have hn : 0 ≤ᵐ[volume] e.priceChange N :=
    (ordinary e).mono fun _ => priceChange_nonneg he N
  rw [weightMass_eq N e.X_measurable,← hi',ofReal_integral_eq_lintegral_ofReal hi hn]
  let F := fun b p => ∑' z, ENNReal.ofReal (e.density z b p)
  have hm : Measurable (Function.uncurry F) :=
    Measurable.tsum (fun z => (e.density_measurable z).ennreal_ofReal)
  symm
  calc
    _ = ∫⁻ b, ∫⁻ p, F b p ∂law 0 N :=
      lintegral_congr_ae ((ordinary e).mono fun _ => priceChange_density he N)
    _ = ∫⁻ p, (∫⁻ b, F b p) ∂law 0 N := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := lintegral_congr_ae ((marked N).mono fun _ => e.density_integral)

end Experiment

end Response

end
end KPZ
