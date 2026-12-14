module

public import KPZ.Response.MarkIntegral
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

open ProbabilityTheory

@[fun_prop] theorem measurable_historyLaw (B : Box) : Measurable (historyLaw B) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [historyLaw,Measure.sum_apply _ hS, smul_apply,smul_eq_mul]
  exact Measurable.tsum fun n =>
    (Response.Marks.measurable_weight _ _).mul measurable_const

@[fun_prop] theorem measurable_clocks : Measurable clocks := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => Measurable fun t => clocks t S)
    (s := measurableCylinders (fun _ : Box => History)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun S hS => ?_) (fun S hS h => ?_)
    (fun f hd hm h => ?_)
  · obtain ⟨J,T,hT,rfl⟩ := (mem_measurableCylinders _).mp hS
    simp_rw [(clocks_projective _).measure_cylinder J hT]
    exact Measure.measurable_measure.mp
      ((Measure.measurable_map (views J) .of_discrete).comp (measurable_historyLaw _)) T hT
  · simpa [measure_compl hS (measure_ne_top _ _)] using h.const_sub 1
  · simpa [measure_iUnion hd hm] using Measurable.tsum h

namespace Response.Marks

open scoped ENNReal

@[fun_prop] theorem measurable_cutsLaw (t : ℝ≥0) : Measurable (cutsLaw t) := by
  let μ : Kernel ℝ Slice := ⟨fun s => clocks s.toNNReal,by fun_prop⟩
  let ν : Kernel ℝ Slice := ⟨fun s => clocks ((t:ℝ)-s).toNNReal,by fun_prop⟩
  have : IsMarkovKernel μ := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (clocks _))⟩
  have : IsMarkovKernel ν := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (clocks _))⟩
  have he : cutsLaw t = ⇑(μ ×ₖ ν) := funext fun s => (Kernel.prod_apply μ ν s).symm
  rw [he]
  exact Kernel.measurable _

theorem time_law (x : ℤ) (t : ℝ≥0) :
    law x t = (volume.restrict (Set.Ioc (0:ℝ) t)).bind (cutsLaw t) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) t)
  have hm : AEMeasurable (cutsLaw t) μ := (measurable_cutsLaw t).aemeasurable
  have : IsFiniteMeasure (μ.bind (cutsLaw t)) := by
    constructor
    rw [Measure.bind_apply .univ hm]
    simp only [measure_univ,lintegral_one]
    exact measure_lt_top _ _
  have hco : ∀ᵐ p ∂μ.bind (cutsLaw t), Coherent p := by
    rw [ae_iff]
    change (μ.bind (cutsLaw t)) {p | Coherent p}ᶜ = 0
    rw [Measure.bind_apply measurable_coherent.compl hm, ← lintegral_zero (μ := μ)]
    apply lintegral_congr
    intro s
    apply ae_iff.mp (show ∀ᵐ p ∂cutsLaw t s, Coherent p from ?_)
    exact (Measure.quasiMeasurePreserving_fst.ae (clocks_consistent _)).and
      (Measure.quasiMeasurePreserving_snd.ae (clocks_consistent _))
  refine ext_views (ae_coherent x t) hco fun A => ?_
  refine ⟨insert x A,Finset.subset_insert x A,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (measurable_atBox _),lintegral_map hF (measurable_atBox _),
    Measure.lintegral_bind (f := fun p => F (atBox (insert x A) p)) hm (hF.comp (measurable_atBox _)).aemeasurable]
  exact box_integral (Finset.mem_insert_self x A) t F

theorem insertion (x : ℤ) (t : ℝ≥0) {F : Slices → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∑ k ∈ Finset.range (count x ω), F (splitAt x k ω) ∂clocks t =
      ∫⁻ s in Set.Ioc (0:ℝ) t, ∫⁻ p, F p ∂cutsLaw t s := by
  rw [← lintegral_law x t hF,time_law,Measure.lintegral_bind
    (measurable_cutsLaw t).aemeasurable hF.aemeasurable]

end Response.Marks

end
end KPZ
