module

public import KPZ.Intervals.Laws

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {s t u : ℝ}

theorem triple_law (s t u : ℝ) :
    partition [s,t,u] = ((clocks (duration s t)).prod (clocks (duration t u))).map
      (fun p => attach s t p.1 (attach t u p.2 blank)) := by
  have hm : Measurable (fun ω : Slice => (ω,blank)) := measurable_id.prodMk measurable_const
  rw [partition,fromCut,fromCut,fromCut,step,step, Measure.prod_dirac,
    Measure.map_map (measurable_attach t u) hm]
  have he := Measure.map_prod_map (clocks (duration s t)) (clocks (duration t u)) measurable_id
    ((measurable_attach t u).comp hm)
  rw [Measure.map_id] at he
  rw [he,Measure.map_map (measurable_attach _ _) (by fun_prop)]
  rfl

theorem concat (hst : s ≤ t) (htu : t ≤ u) :
    ∀ᵐ ρ ∂process, ρ (s,u) = join (ρ (s,t),ρ (t,u)) := by
  rcases hst.eq_or_lt with rfl|hst
  · filter_upwards [inactive (s := s) le_rfl] with ρ hρ
    simp [hρ]
  rcases htu.eq_or_lt with rfl|htu
  · filter_upwards [inactive (s := t) le_rfl] with ρ hρ
    simp [hρ]
  have hl : [s,t,u].SortedLT := by
    simp [List.sortedLT_cons,hst,htu,hst.trans htu, List.sortedLT_nil]
  have hm : MeasurableSet {ρ : Timeline | ρ (s,u) = join (ρ (s,t),ρ (t,u))} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_join.comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  apply (process_partition hl).ae hm
  · intro ρ η he
    dsimp only
    rw [he s (by simp) u (by simp), he s (by simp) t (by simp), he t (by simp) u (by simp)]
  rw [triple_law,ae_map_iff (by fun_prop) hm]
  exact ae_of_all _ fun p => by simp [attach,blank,hst.le,htu.le,hst.not_ge,htu.not_ge]

end
end KPZ.Intervals
