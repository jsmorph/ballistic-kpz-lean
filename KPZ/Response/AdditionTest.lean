module

public import KPZ.Response.Addition

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Addition

variable {S T : Set Tile} {A G : Set Input} {η : ℝ} (a : Addition S A)

theorem reads_on (hst : S ⊆ T) {x y : Input} (h : Set.EqOn x y T) (z : Noise) :
    Set.EqOn (a.act (x,z)) (a.act (y,z)) T := by
  intro i hi
  by_cases hs : i ∈ S
  · exact a.reads (h.mono hst) z hs
  exact ((a.support x z hs).symm.trans (h hi)).trans (a.support y z hs)

def passes (G : Set Input) : Set Input :=
  {y | 1/2 ≤ noiseLaw.real {z | a.act (y,z) ∈ G}}

theorem passes_depends (hst : S ⊆ T) (hg : Depends T G) : Depends T (a.passes G) := by
  intro x y h
  have he : {z | a.act (x,z) ∈ G} = {z | a.act (y,z) ∈ G} :=
    Set.ext fun z => hg (a.reads_on hst h z)
  exact iff_of_eq (congrArg (fun V => 1/2 ≤ noiseLaw.real V) he)

theorem passes_measurable (hm : MeasurableSet G) : MeasurableSet (a.passes G) :=
  measurableSet_le measurable_const
    (measurable_measure_prodMk_left (ν := noiseLaw) (hm.preimage a.measurable)).ennreal_toReal

theorem output_bound (ha : MeasurableSet A) (hp : 0 < law.real A) (hm : MeasurableSet G)
    (h : law.real (A ∩ G) ≤ law.real A * η) :
    (law.prod noiseLaw).real (a.act ⁻¹' G) ≤ η := by
  rw [a.localLaw.measureReal_preimage hm.nullMeasurableSet,Measure.real,cond_apply ha,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact (inv_mul_le_iff₀ hp).mpr h

/-- The input test in (enc-force). -/
theorem test_bound (ha : MeasurableSet A) (hp : 0 < law.real A) (hm : MeasurableSet G)
    (h : law.real (A ∩ Gᶜ) ≤ law.real A * η) : law.real (a.passes G)ᶜ ≤ 2*η := by
  let U := a.act ⁻¹' G
  have hu : MeasurableSet U := hm.preimage a.measurable
  let f := fun x => noiseLaw (Prod.mk x ⁻¹' Uᶜ)
  have hf : Measurable f := measurable_measure_prodMk_left hu.compl
  have hs : (a.passes G)ᶜ ⊆ {x | ENNReal.ofReal (1/2) ≤ f x} := by
    intro x hx
    have he : noiseLaw.real (Prod.mk x ⁻¹' U) < 1/2 := lt_of_not_ge hx
    have hg : 1/2 ≤ (f x).toReal := by
      change _ ≤ noiseLaw.real (Prod.mk x ⁻¹' Uᶜ)
      rw [Set.preimage_compl,probReal_compl_eq_one_sub (hu.preimage measurable_prodMk_left)]
      linarith
    exact (ENNReal.ofReal_le_ofReal hg).trans ENNReal.ofReal_toReal_le
  have hb := mul_meas_ge_le_lintegral₀ (μ := law) hf.aemeasurable (ENNReal.ofReal (1/2))
  change _ ≤ ∫⁻ x, noiseLaw (Prod.mk x ⁻¹' Uᶜ) ∂law at hb
  rw [← Measure.prod_apply hu.compl] at hb
  have hd := ENNReal.toReal_mono (measure_ne_top _ _) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at hd
  have ht := hd.trans (a.output_bound ha hp hm.compl h)
  refine (measureReal_mono hs).trans ?_
  unfold Measure.real
  linarith

end Addition

end Coordinates

end Response

end
end KPZ
