module

public import KPZ.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Real Topology Filter Set
open scoped NNReal
noncomputable section

theorem GOE.tracyWidom_singleton (s : ℝ) :
    (GOE.tracyWidom : Measure ℝ) {s} = 0 := by
  change GOE.matrix_limit.cumulative.measure {s} = 0
  have hc : Continuous GOE.matrix_limit.cumulative :=
    RMTFoundations.AiryKernel.TW1R_continuous
  rw [StieltjesFunction.measure_singleton, hc.continuousWithinAt.leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

theorem FlatLimit.floor_cdf {a : ℝ} (h : FlatLimit cubeScale a GOE.tracyWidom)
    (ha : 0 < a) (s : ℝ) :
    Tendsto (fun t : ℝ≥0 =>
      (clocks t).real {ω | (height 0 ω : ℤ) ≤ ⌊speed*t + a*cubeScale t*s⌋})
      atTop (𝓝 ((GOE.tracyWidom : Measure ℝ).real (Iic s))) := by
  have hw : Tendsto (fun t => (clocks t).toProbabilityMeasure.map (fluctuation cubeScale t))
      atTop (𝓝 (GOE.tracyWidom.map (fun x => a*x))) := h.distribution.tendsto
  have hb : ((GOE.tracyWidom : Measure ℝ).map (fun x => a*x)) (frontier (Iic (a*s))) = 0 := by
    rw [frontier_Iic, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    convert GOE.tracyWidom_singleton s using 2
    ext x
    simp [ha.ne']
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw
    (E := Iic (a*s)) hb
  change Tendsto (fun t => (clocks t).map (fluctuation cubeScale t) (Iic (a*s)))
    atTop (𝓝 ((GOE.tracyWidom : Measure ℝ).map (fun x => a*x) (Iic (a*s)))) at ht
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    show (fun x => a*x) ⁻¹' Iic (a*s) = Iic s from by
      ext x
      exact mul_le_mul_iff_right₀ ha] at ht
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _) |>.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, Measure.real,
    Measure.map_apply (measurable_fluctuation _ _) measurableSet_Iic]
  congr 2
  ext ω
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq, fluctuation, div_le_iff₀ (cubeScale_pos ht),
    Int.le_floor, Int.cast_natCast, sub_le_iff_le_add']
  rw [mul_right_comm a s]

theorem flat_cdf :
    ∃ a : ℝ, 0 < a ∧ FlatLimit cubeScale a GOE.tracyWidom ∧
      ∀ s : ℝ, Tendsto (fun t : ℝ≥0 =>
        (clocks t).real {ω | (height 0 ω : ℤ) ≤ ⌊speed*t + a*cubeScale t*s⌋})
        atTop (𝓝 ((GOE.tracyWidom : Measure ℝ).real (Iic s))) ∧
      Tendsto (fun m => (GOE.law m).real {ω | GOE.edge m ω ≤ s})
        atTop (𝓝 ((GOE.tracyWidom : Measure ℝ).real (Iic s))) := by
  obtain ⟨_,a,ν,ha,hν,_,hl⟩ := theorem_1_1
  obtain rfl := goe_unique GOE.tracyWidom_edge hν
  exact ⟨a,ha,hl,fun s => ⟨hl.floor_cdf ha s,
    by rw [show (GOE.tracyWidom : Measure ℝ).real (Iic s) = _ from GOE.matrix_limit.cdf s]
       exact GOE.matrix_limit s⟩⟩

end
end KPZ
