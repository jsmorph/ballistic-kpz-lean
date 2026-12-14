module

public import KPZ.FreeTail
public import KPZ.Inverse

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

theorem partition_geometric {z ε : ℝ} (hz : 0 ≤ z) (he : 0 < ε) (t : ℝ≥0) :
    partition z t ≤ exp ((exp ((z+ε)*speed) - 1)*t) * (1 - exp (-ε))⁻¹ := by
  let w := (z+ε)*speed
  have hw : 0 ≤ w := mul_nonneg (by positivity) speed_pos.le
  have hg := hasSum_geometric_of_lt_one (exp_pos (-ε)).le (exp_lt_one_iff.mpr (by linarith))
  have hf : Measurable (fun n : ℕ => ENNReal.ofReal (exp (z * n))) := .of_discrete
  have hi := (seed_exp_integrable t 0 hz)
  have hn : 0 ≤ exp ((exp w - 1)*t) * (1 - exp (-ε))⁻¹ :=
    mul_nonneg (exp_pos _).le (inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))))
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  rw [partition,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le),
    ← lintegral_map hf (measurable_seed 0),lintegral_countable',← hg.tsum_eq,
    ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (exp_pos _).le n) hg.summable,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [Measure.map_apply (measurable_seed _) (measurableSet_singleton _)]
  have hs : seed 0 ⁻¹' {k} ⊆ {ω | k ≤ seed 0 ω} := fun _ h => (show _ = k from h).ge
  apply le_trans (mul_le_mul_of_nonneg_left ((measure_mono hs).trans (free_upper_mgf t k hw)) zero_le)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_nat_mul,← exp_add,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_monotone
  have hh : w * (k / speed) = (z+ε)*k := by
    unfold w
    rw [mul_assoc,mul_div_cancel₀ _ speed_pos.ne']
  rw [hh]
  exact le_of_eq (by ring)

theorem pressure_poisson {z : ℝ} (hz : 0 ≤ z) : pressure z ≤ exp (z*speed) - 1 - z*speed := by
  suffices h : ∀ ε : ℝ, 0 < ε → pressure z + z*speed ≤ exp ((z+ε)*speed) - 1 by
    have hl := (((tendsto_id (α := ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))).const_add z).mul_const speed
    have hu := hl.rexp.sub_const 1
    rw [add_zero] at hu
    rw [le_sub_iff_add_le]
    apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  intro ε hε
  let A := exp ((z+ε)*speed) - 1
  let C := (1 - exp (-ε))⁻¹
  have hc : 0 < C := inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have hl := ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop (log C)).const_add A
  rw [add_zero] at hl
  apply le_of_tendsto_of_tendsto (logPartition_limit hz) hl
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp := NNReal.coe_pos.mpr ht
  have h : logPartition z t ≤ log (exp (A*t)*C) := log_le_log (partition_pos hz t)
    (partition_geometric hz hε t)
  rw [log_mul (exp_pos _).ne' hc.ne',log_exp] at h
  apply (div_le_div_of_nonneg_right h hp.le).trans_eq
  rw [add_div,mul_div_cancel_right₀ _ hp.ne']
  rfl

theorem pressure_quadratic {z : ℝ} (hz : 0 ≤ z) (hu : z*speed ≤ 1) :
    pressure z ≤ (z*speed)^2 := by
  have h := Target.exp_quadratic
    (show |z*speed| ≤ 1 by rw [abs_of_nonneg (mul_nonneg hz speed_pos.le)]; exact hu)
  linarith [pressure_poisson hz]

theorem beta_upper {s : ℝ≥0} (hs : 1 ≤ s) : beta s ≤ speed * √(s : ℝ) := by
  have ht := NNReal.coe_le_coe.mpr hs
  rw [NNReal.coe_one] at ht
  have hr : 1 ≤ √(s : ℝ) := by simpa using sqrt_le_sqrt ht
  have hv := speed_pos
  have hp := zero_lt_one.trans_le hr
  have hb : 1 ≤ speed * √(s : ℝ) := one_le_mul_of_one_le_of_one_le speed_lower hr
  obtain ⟨hz,he⟩ := tilt_spec (zero_lt_one.trans_le hs)
  refine max_le hb ?_
  rw [div_le_iff₀ hz,mul_comm,← div_le_iff₀ (mul_pos hv hp)]
  let z := 1 / (speed * √(s : ℝ))
  have h : z * speed = 1 / √(s : ℝ) := by unfold z; field_simp
  have hu := pressure_quadratic (z := z) (by unfold z; positivity) (by
    rw [h,div_le_iff₀ hp,one_mul]; exact hr)
  rw [h,div_pow,one_pow,sq_sqrt s.coe_nonneg,← he] at hu
  by_contra! hlt
  have hlo : 0 < pressure z := (show 0 < pressure (tilt s) by rw [he]; positivity).trans_le
    (pressure_mono hz.le (by change 0 ≤ z; unfold z; positivity) hlt.le)
  exact (pressure_lt hz.le hlt hlo).not_ge hu

end
end KPZ
