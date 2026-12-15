module

public import KPZ.Response.CylinderCut
public import KPZ.Response.AnnulusSeam

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Cylinder

open Exposure
open scoped ENNReal

open Calibration Fields Diameter
open Ramp (Prices)

variable {a b r : ℝ≥0}

private theorem early {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : Input → X} (hf : MeasurePreserving f law μ) (B : Box) :
    MeasurePreserving (fun y => (read y 0 0 B,f y)) law ((historyLaw B 0).prod μ) := by
  rw [historyLaw_zero,Measure.dirac_prod]
  have h : MeasurePreserving (Prod.mk ([] : History)) μ (μ.map (Prod.mk ([] : History))) :=
    ⟨by fun_prop,rfl⟩
  apply (h.comp hf).congr (((measurable_pi_apply B).comp (read_law 0 0).measurable).prodMk hf.measurable)
  filter_upwards [timeline_law.quasiMeasurePreserving.ae (inactive (s := 0) le_rfl)]
    with y hy
  exact Prod.ext (congrFun hy B).symm rfl

theorem halves_law (ha : a ≤ r) (B : Box) :
    MeasurePreserving (fun y => halves y B r a) law
      ((historyLaw B a).prod (historyLaw B (r-a))) := by
  rcases a.coe_nonneg.eq_or_lt with h|h
  · have he : a = 0 := NNReal.coe_injective h.symm
    subst a
    rw [tsub_zero]
    simpa [halves,Function.comp_def,duration] using early ((clocks_in _ B).comp (read_law 0 r)) B
  have hf := Annulus.split_law r (a := a) ⟨h,NNReal.coe_le_coe.mpr ha⟩
  simpa [halves,Function.comp_def,Annulus.split,Marks.cutsLaw,← NNReal.coe_sub ha]
    using ((clocks_in _ B).prod (clocks_in _ B)).comp hf

theorem three_law (hab : a < b) (hb : b ≤ r) (B : Box) :
    MeasurePreserving (fun y => three y B r a b) law
      ((historyLaw B a).prod ((historyLaw B (b-a)).prod (historyLaw B (r-b)))) := by
  rcases a.coe_nonneg.eq_or_lt with h|h
  · have he : a = 0 := NNReal.coe_injective h.symm
    subst a
    rw [tsub_zero]
    exact early (halves_law hb B) B
  exact (three_histories (NNReal.coe_pos.mp h) hab hb B).comp timeline_law

theorem divided_bound (hab : a < b) (hb : b ≤ r) (P : Prices) (E : Box) (Z L : ℝ)
    (z : ℤ) (R : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (h : window z (2*R) ⊆ E → ∀ F : Prices, (historyLaw E (b-a)).real (strip F E Z L z R) ≤ ε) :
    law.real {y | three y E r a b ∈ divided P E Z L z R} ≤ ε := by
  change law.real ((fun y => three y E r a b) ⁻¹' divided P E Z L z R) ≤ ε
  rw [(three_law hab hb E).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply triple_bound
  intro x y
  by_cases hh : window z (2*R) ⊆ E
  · exact le_trans (measureReal_mono (fun _ h => h.2)) (h hh (P.sub x y))
  simpa [divided,hh]

end Cylinder

end Coordinates

end Response

end
end KPZ
