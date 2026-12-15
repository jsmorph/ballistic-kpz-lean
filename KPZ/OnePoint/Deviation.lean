module

public import KPZ.Theorem
public import KPZ.Rescaling

@[expose] public section

namespace KPZ

open MeasureTheory ProbabilityTheory Real Topology Filter Asymptotics
open scoped NNReal
noncomputable section

def deviationScale (t : ℝ≥0) := √(heightVariance t) / √(lawVariance GOE.tracyWidom)

theorem FlatLimit.deviation_ratio {a : ℝ} (h : FlatLimit cubeScale a GOE.tracyWidom)
    (ha : 0 < a) : Tendsto (fun t => deviationScale t / cubeScale t) atTop (𝓝 a) := by
  have ht := h.variance_expansion.sqrt.div_const √(lawVariance GOE.tracyWidom)
  rw [sqrt_mul (sq_nonneg _),sqrt_sq ha.le,
    mul_div_cancel_right₀ _ (sqrt_pos.mpr GOE.tracyWidom_variance).ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [sqrt_div (show 0 ≤ heightVariance t from variance_nonneg _ _),
    sqrt_sq (cubeScale_pos ht).le, deviationScale, div_right_comm]

theorem FlatLimit.deviation_regular {a : ℝ} (h : FlatLimit cubeScale a GOE.tracyWidom)
    (ha : 0 < a) {u : ℝ≥0} (hu : 0 < u) :
    Tendsto (fun t => deviationScale (u*t) / deviationScale t) atTop (𝓝 (cubeScale u)) := by
  have ht := h.deviation_ratio ha
  have hr := ((ht.comp (tendsto_id.const_mul_atTop hu)).div ht ha.ne').mul_const (cubeScale u)
  rw [div_self ha.ne', one_mul] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have he : cubeScale (u*t) = cubeScale u * cubeScale t :=
    by rw [cubeScale,NNReal.coe_mul,Real.mul_rpow u.coe_nonneg t.coe_nonneg]; rfl
  simp only [Pi.div_apply, Function.comp_apply, id_eq, he]
  have hu' := cubeScale_pos hu
  have ht' := cubeScale_pos ht
  field_simp

theorem deviation_limit :
    ∃ a : ℝ, 0 < a ∧ FlatLimit cubeScale a GOE.tracyWidom ∧
      Tendsto (fun t => deviationScale t / cubeScale t) atTop (𝓝 a) ∧
      (∀ u : ℝ≥0, 0 < u →
        Tendsto (fun t => deviationScale (u*t) / deviationScale t) atTop (𝓝 (cubeScale u))) ∧
      FlatLimit deviationScale 1 GOE.tracyWidom ∧
      (fun t : ℝ≥0 => mean t - (speed*t + moment GOE.tracyWidom 1*deviationScale t))
        =o[atTop] deviationScale := by
  obtain ⟨_,a,ν,ha,hν,_,hl⟩ := theorem_1_1
  obtain rfl := goe_unique GOE.tracyWidom_edge hν
  have hr := hl.deviation_ratio ha
  have ht := hr.inv₀ ha.ne'
  simp only [inv_div] at ht
  have hd := hl.rescale (v := deviationScale)
    ((eventually_gt_atTop 0).mono fun _ ht => (cubeScale_pos ht).ne') ht
  rw [inv_mul_cancel₀ ha.ne'] at hd
  refine ⟨a,ha,hl,hr,fun _ hu => hl.deviation_regular ha hu,hd,?_⟩
  have hp : ∀ᶠ t in atTop, deviationScale t ≠ 0 := by
    filter_upwards [hr.eventually (lt_mem_nhds ha)] with t ht
    exact (div_ne_zero_iff.mp (ne_of_gt ht)).1
  apply isLittleO_of_tendsto'
  · exact hp.mono fun _ ht h0 => (ht h0).elim
  have hm := hd.mean_expansion.sub_const (moment GOE.tracyWidom 1)
  rw [one_mul,sub_self] at hm
  refine hm.congr' ?_
  filter_upwards [hp] with t ht
  rw [← sub_sub,sub_div (mean t - speed*t),mul_div_cancel_right₀ _ ht]

end
end KPZ
