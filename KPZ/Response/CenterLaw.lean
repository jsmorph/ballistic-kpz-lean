module

public import KPZ.Response.ReadClocks
public import KPZ.Response.MarkSites
public import KPZ.Response.MarkTime
public import KPZ.Intervals.Symmetry

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

abbrev Center := ℤ × ℝ
abbrev Sample := Center × Input

def centers (N : ℝ≥0) : Measure Center :=
  Measure.count.prod (volume.restrict (Set.Ioc (0:ℝ) N))

instance (N : ℝ≥0) : SigmaFinite (centers N) := by unfold centers; infer_instance

def markedLaw (N : ℝ≥0) : Measure Sample := (centers N).prod law

instance (N : ℝ≥0) : SigmaFinite (markedLaw N) := by unfold markedLaw; infer_instance

def field (z : ℤ) (y : Input) := spaceMap (Equiv.addRight z).symm (timeline y)

theorem field_law (z : ℤ) : MeasurePreserving (field z) law process :=
  (spaceMap_law (Equiv.addRight z).symm).comp timeline_law

theorem measurable_field :
    Measurable (fun p : ℤ × Input × Interval => field p.1 p.2.1 p.2.2) :=
  measurable_from_prod_countable_right fun z =>
    (relabel_clocks (Equiv.addRight z).symm 0).measurable.comp measurable_read

@[fun_prop] theorem field_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Input}
    {z : Ω → ℤ} {q : Ω → Interval} (hz : Measurable z) (hf : Measurable f) (hq : Measurable q) :
    Measurable (fun x => field (z x) (f x) (q x)) :=
  measurable_field.comp (hz.prodMk (hf.prodMk hq))

def cuts (N : ℝ≥0) (p : Sample) : Marks.Slices :=
  (field p.1.1 p.2 (-p.1.2,0),field p.1.1 p.2 (0,(N:ℝ)-p.1.2))

def site (N : ℝ≥0) (p : Sample) : Experiment.Site := (p.1.1,cuts N p)

@[fun_prop] theorem cuts_measurable (N : ℝ≥0) : Measurable (cuts N) := by
  unfold cuts
  fun_prop

@[fun_prop] theorem site_measurable (N : ℝ≥0) : Measurable (site N) := by
  unfold site
  fun_prop

theorem cuts_law (N : ℝ≥0) {c : Center} (hc : c.2 ∈ Set.Ioc (0:ℝ) N) :
    MeasurePreserving (fun y => cuts N (c,y)) law (Marks.cutsLaw N c.2) := by
  have hu : Uses {0,(N:ℝ)-c.2} (fun ξ => ξ (0,(N:ℝ)-c.2)) :=
    fun _ _ h => h _ (by simp) _ (by simp)
  have hj := future_joint (neg_neg_of_pos hc.1) (measurable_pi_apply _) hu (by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl
    · exact le_rfl
    · exact sub_nonneg.mpr hc.2)
  rw [(clock_law _ _).map_eq] at hj
  simp only [duration,zero_sub,neg_neg,sub_zero] at hj
  exact hj.comp (field_law c.1)

theorem site_law (N : ℝ≥0) :
    MeasurePreserving (site N) (markedLaw N) (Experiment.siteLaw N) := by
  refine ⟨site_measurable N,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hm : Measurable (fun p => f (site N p)) := hf.comp (site_measurable N)
  rw [markedLaw,centers,Experiment.siteLaw,lintegral_map hf (site_measurable N),
    lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right.aemeasurable,
    lintegral_prod _ hf.aemeasurable,Marks.time_law]
  apply lintegral_congr
  intro z
  rw [Measure.lintegral_bind (f := fun p => f (z,p)) (Marks.measurable_cutsLaw _).aemeasurable
    (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (cuts_law N (c := (z,s)) hs).lintegral_comp
    (f := fun p => f (z,p)) (hf.comp (measurable_const.prodMk measurable_id))

end Coordinates

end Response

end
end KPZ
