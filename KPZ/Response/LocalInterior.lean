module

public import KPZ.Response.LocalCover
public import KPZ.Response.AdditionTest

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {A G P : Set Input} {S T : Set Tile}

theorem Depends.compl (hd : Depends S P) : Depends S Pᶜ :=
  fun _ _ h => not_congr (hd h)

theorem Depends.interior (hd : Depends S P) :
    ∃ U, U ⊆ P ∧ MeasurableSet U ∧ Depends S U ∧
      ∀ G, MeasurableSet G → G ≤ᵐ[law] P → G ≤ᵐ[law] U := by
  obtain ⟨V,hv,hm,hl,he⟩ := hd.compl.cover
  refine ⟨Vᶜ,Set.compl_subset_comm.mp hv,hm.compl,hl.compl,?_⟩
  intro G hg h
  have hu : Pᶜ ≤ᵐ[law] V ∩ Gᶜ := by
    filter_upwards [h] with y hy hp using ⟨hv hp,mt hy hp⟩
  have he' : V ∩ Gᶜ =ᵐ[law] V :=
    ae_eq_of_subset_of_measure_ge Set.inter_subset_left
      (he.le.trans (measure_mono_ae hu)) (hm.inter hg.compl).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [he'] with y hy hG hV
  exact (show y ∈ V ∩ Gᶜ from hy.mpr hV).2 hG

theorem Addition.passes_mono_ae (a : Addition S A) (h : G ≤ᵐ[law] P) :
    a.passes G ≤ᵐ[law] a.passes P := by
  have he : ∀ᵐ y ∂ProbabilityTheory.cond law A, y ∈ G → y ∈ P :=
    cond_absolutelyContinuous.ae_le h
  have hf := a.localLaw.quasiMeasurePreserving.ae he
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with y hy hg
  have hh : {z | a.act (y,z) ∈ G} ≤ᵐ[noiseLaw] {z | a.act (y,z) ∈ P} := hy
  exact (show 1/2 ≤ noiseLaw.real {z | a.act (y,z) ∈ G} from hg).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hh))

theorem Addition.strengthen {ξ : ℝ} (a : Addition S A) (h : S ⊆ T) (hm : MeasurableSet G)
    (ht : law.real (a.passes G)ᶜ ≤ ξ) (hp : Depends T P) (he : G ≤ᵐ[law] P) :
    ∃ U, U ⊆ P ∧ MeasurableSet U ∧ Depends T U ∧
      Depends T (a.passes U) ∧ law.real (a.passes U)ᶜ ≤ ξ := by
  obtain ⟨U,hu,hU,hd,hg⟩ := hp.interior
  refine ⟨U,hu,hU,hd,a.passes_depends h hd,?_⟩
  have hc : (a.passes U)ᶜ ≤ᵐ[law] (a.passes G)ᶜ := by
    filter_upwards [a.passes_mono_ae (hg G hm he)] with y hy using mt hy
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hc)).trans ht

end Coordinates

end Response

end
end KPZ
