module

public import KPZ.ClockPath.Basic
public import KPZ.Response.ReadClocks
public import Mathlib.Probability.Independence.Process.Basic

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Response.Coordinates
open scoped NNReal
noncomputable section

private def columns (ξ : Timeline) (i m : ℤ) := observe ξ (m,i)

private def columnLaw := Measure.infinitePi fun _ : ℤ => unitLaw

private instance : IsProbabilityMeasure columnLaw := by unfold columnLaw; infer_instance

private theorem column_law :
    MeasurePreserving columns process (Measure.infinitePi fun _ => columnLaw) := by
  have hs : MeasurePreserving (fun y : Input => fun p : Tile => y p.swap) law law :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj Prod.swap_injective⟩
  have hc : MeasurePreserving (MeasurableEquiv.curry ℤ ℤ Counts) law
      (Measure.infinitePi fun _ => columnLaw) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,Measure.infinitePi_map_curry (fun _ _ => unitLaw)⟩
  exact hc.comp (hs.comp observe_law)

private theorem column_independent :
    iIndepFun (fun i ξ => columns ξ i) process := by
  have hm (i : ℤ) : Measurable (fun ξ => columns ξ i) :=
    (measurable_pi_apply _).comp column_law.measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have he (i : ℤ) : process.map (fun ξ => columns ξ i) = columnLaw := by
    change process.map ((fun p => p i) ∘ columns) = _
    rw [← Measure.map_map (measurable_pi_apply _) column_law.measurable, column_law.map_eq,
      Measure.infinitePi_map_eval]
  simp_rw [he]
  exact column_law.map_eq

private def localView (i : ℤ) (x : ℤ → Counts) (t : ℝ) :=
  read (fun p => x p.1) 0 t {i}

private theorem measurable_localView (i : ℤ) : Measurable (localView i) := by
  refine Measurable.of_eval fun t => (measurable_pi_apply _).comp ?_
  exact read_measurable (Measurable.of_eval fun _ => measurable_pi_apply _)
    measurable_const measurable_const

theorem independent_sites (w : ℝ → Timeline → Slice)
    (he : ∀ t, ∀ᵐ ξ ∂process, w t ξ = ξ (0,t)) :
    iIndepFun (fun i ξ t => w t ξ {i}) process := by
  have h : iIndepFun (fun i ξ t => localView i (columns ξ i) t) process :=
    column_independent.comp localView measurable_localView
  apply iIndepFun.process_congr (X := fun i t ξ => localView i (columns ξ i) t) h
  intro i t
  filter_upwards [he t,read_observe 0 t] with ξ hw hr
  rw [hw,← hr]
  exact local_read fun _ _ _ x hx => by rw [Finset.mem_singleton.mp hx]; rfl

end
end KPZ.ClockPath
