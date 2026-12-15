import StatementCheck
import KPZ.ClockPath.General

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal KPZ

namespace StatementCheck

theorem clocks_exist : ClocksExist := by
  have h := KPZ.ClockPath.poisson_count
  exact ⟨KPZ.Intervals.Timeline,inferInstance,KPZ.Intervals.process,inferInstance,
    KPZ.ClockPath.count,h.measurable,h.zero,h.monotone,h.right,h.independent,h.increments,h.law⟩

theorem flat_deposition.{u} : FlatDeposition.{u} := by
  obtain ⟨hv,a,ha,hl,h⟩ := KPZ.ClockPath.flat_poisson.{u}
  refine ⟨KPZ.speed,a,KPZ.GOE.tracyWidom,hv,ha,KPZ.GOE.tracyWidom_variance,
    KPZ.GOE.tracyWidom_edge,hl.finite,fun _ hp => hl.absolute_finite hp,?_⟩
  intro Ω _ P _ N hN
  obtain ⟨hm,hz,ho,hr,hi,hj,hk⟩ := hN
  have hn : KPZ.ClockPath.PoissonFamily N P := ⟨hm,hz,ho,hr,hi,hj,hk⟩
  obtain ⟨hs,h⟩ := h hn hn.solves
  obtain ⟨hd,hk,hp,hm,hv⟩ := h (fun _ => 0)
  refine ⟨KPZ.ClockPath.solution N,?_,hs.mono fun _ e => e 0,hd,?_,?_,hk,hp,?_,hv⟩
  · filter_upwards [hn.unique_solution_ae] with ω hw f
    refine Iff.trans ?_ (hw f)
    exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨h₁,h₂,h₃⟩,fun h => ⟨h.initial,h.right,h.update⟩⟩
  · intro t k
    exact ((hn.normalized_law hn.solves (fun _ => 0) t).pow (n := k)).integrable_iff.mpr
      (KPZ.fluctuation_integrable _ _ k)
  · intro t p hp
    exact ((hn.normalized_law hn.solves (fun _ => 0) t).comp (u := fun x => |x|^p)
      (by fun_prop)).integrable_iff.mpr (KPZ.fluctuation_absolute_integrable _ _ hp)
  · simp only [KPZ.moment,pow_one] at hm
    exact hm

#print axioms clocks_exist
#print axioms flat_deposition

end StatementCheck
