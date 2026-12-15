module

public import KPZ.Flat.Initial

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {m : ℕ} {l : ℝ} {β z : Fin m → ℝ}

theorem future (σ : LineLaw) (P Q : FieldLaw) :
    MeasurePreserving (fun w : Double => (w.1.1,w.2))
      ((σ.prod Q).prod P : Measure Double) (σ.prod P) :=
  measurePreserving_fst.comp (flip_last (σ : Measure Line) (Q : Measure Passage)
    (P : Measure Passage))

theorem past (σ : LineLaw) (P Q : FieldLaw) :
    MeasurePreserving Prod.fst ((σ.prod Q).prod P : Measure Double) (σ.prod Q) :=
  measurePreserving_fst

theorem along_mean (σ : LineLaw) (P : FieldLaw) (t : Time) (l : ℝ) (β z : Fin m → ℝ) :
    (∫ w, value l β z 0 (along t w) ∂(σ.prod P : Measure Pair)) =
      statistic σ P t l β z := by simp [statistic,value,along]

theorem against_mean (ha : Adjoint σ Q) (t : Time) (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) :
    (∫ w, value l β z 0 (against t w) ∂(σ.prod Q : Measure Pair)) =
      statistic σ Q t l β z := by
  rw [← along_mean]
  have he := ((ha t).comp (continuous_value l β z 0).measurable).integral_eq
  simpa only [Function.comp_def,value_pin h] using he.symm

theorem left_limit (P : FieldLaw) (hQ : Normalized σ Q) (t : Time)
    (l : ℝ) (β z : Fin m → ℝ) :
    Tendsto (fun n => correlation σ P Q l β z (short n) t 0) atTop
      (𝓝 (statistic σ P t l β z)) := by
  have hi := (via (future σ P Q)
    ((continuous_value l β z 0).measurable.comp (measurable_along t))).integral_eq
  simp only [Function.comp_def] at hi
  rw [← along_mean,← hi]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((continuous_value _ _ _ _).measurable.comp
      (measurable_bridge _ _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun _ => (Jump.norm_character _ _ _ _).le
  have hm := (sign_law hQ.brownian Q).comp (past σ P Q)
  filter_upwards [ae_all_iff.mpr (fun i =>
    hm.quasiMeasurePreserving.ae (initial hQ (z i+0)))] with w hw
  have hb : Tendsto (fun n (i : Fin m) => back (short n) w.1 (z i+0)) atTop
      (𝓝 (fun i => w.1.1 (z i+0))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [back,Function.comp_apply,sign,ContinuousMap.neg_apply,neg_neg] using (hw i).neg
  exact ((Jump.continuous_character l β).tendsto
    (Profiles.evolve t (w.1.1,w.2) 0,fun i => w.1.1 (z i+0))).comp
      (tendsto_const_nhds.prodMk_nhds hb)

theorem right_limit (hP : Normalized σ P) (ha : Adjoint σ Q) (t : Time)
    (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) :
    Tendsto (fun n => correlation σ P Q l β z t (short n) 0) atTop
      (𝓝 (statistic σ Q t l β z)) := by
  have hi := (via (past σ P Q)
    ((continuous_value l β z 0).measurable.comp (measurable_against t))).integral_eq
  simp only [Function.comp_def] at hi
  rw [← against_mean ha t h,← hi]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((continuous_value _ _ _ _).measurable.comp
      (measurable_bridge _ _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => ae_of_all _ fun _ => (Jump.norm_character _ _ _ _).le
  filter_upwards [(future σ P Q).quasiMeasurePreserving.ae (initial hP 0)] with w hw
  exact ((Jump.continuous_character l β).tendsto
    (w.1.1 0,fun i => back t w.1 (z i+0))).comp (hw.prodMk_nhds tendsto_const_nhds)

theorem tests (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.Averaged σ P Q) (t : Time) :
    Tests σ P Q t := by
  intro m l β z h
  exact tendsto_nhds_unique_of_eventuallyEq (left_limit P hQ t l β z)
    (right_limit hP ha t h z) ((short_limit.eventually (gt_mem_nhds t.property)).mono
      (fun _ ht => swap hP hQ hs ha he h z ht))

theorem agreement (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.Averaged σ P Q) (t : Time) :
    Agreement σ P Q t :=
  Tests.agreement (tests hP hQ hs ha he t) (pinned hP)

theorem realizes (hP : Normalized σ P) (hQ : Normalized σ Q) (hs : Growth σ)
    (ha : Adjoint σ Q) (he : Jump.Averaged σ P Q)
    {μ : ProbabilityMeasure ℝ} {a : ℝ} (hr : Slabs.Realizes Q μ a) :
    Slabs.Realizes P μ a :=
  transfer hP hQ hs (agreement hP hQ hs ha he) hr

end
end KPZ.Flat
