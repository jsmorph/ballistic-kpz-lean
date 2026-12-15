module

public import KPZ.Mixing.MeanTest

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Complex

def phase (x : ℝ) := Complex.exp (I*x)

@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

@[fun_prop] theorem measurable_phase : Measurable phase := continuous_phase.measurable

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := norm_exp_I_mul_ofReal _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase,ofReal_add,mul_add,Complex.exp_add]

private theorem bounded (x : ℝ) : ‖phase x - 1‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  norm_num

theorem phase_first (x : ℝ) : ‖phase x - 1‖ ≤ 2 * |x| := by
  rcases le_or_gt |x| 1 with hx|hx
  · simpa [phase] using Complex.norm_exp_sub_one_le
      (x := I*x) (by simpa using hx)
  exact (bounded x).trans (by linarith)

theorem phase_second (x : ℝ) : ‖phase x - 1 - I*x‖ ≤ 3 * |x|^2 := by
  rcases le_or_gt |x| 1 with hx|hx
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := I*x) (by simpa using hx)
    apply h.trans
    simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
    linarith only [sq_nonneg |x|]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
  nlinarith only [hx,bounded x]

theorem phase_third (x : ℝ) : ‖phase x - 1 - I*x + (x:ℂ)^2/2‖ ≤ 4 * |x|^3 := by
  rcases le_or_gt |x| 1 with hx|hx
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (I*x) 3
    rw [show (∑ m ∈ Finset.range 3,(I*x)^m / ↑m.factorial) =
        (1 + I*x - (x:ℂ)^2/2) by
      norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,I_sq]
      ring] at h
    rw [show phase x - 1 - I*x + (x:ℂ)^2/2 =
        phase x - (1+I*x-(x:ℂ)^2/2) by ring]
    apply h.trans
    simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
    rw [mul_comm (|x|^3)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.exp_le_exp.mpr hx).trans (by linarith only [Real.exp_one_lt_three])
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_pow,norm_real,Real.norm_eq_abs,norm_ofNat]
  nlinarith only [phase_second x,mul_le_mul_of_nonneg_right hx.le (sq_nonneg |x|),sq_nonneg |x|]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

theorem phase_integrable [IsFiniteMeasure μ] (hx : Measurable X) :
    Integrable (fun z => phase (X z)) μ :=
  Integrable.of_bound (measurable_phase.comp hx).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (norm_phase _).le)

theorem phase_integrable_mul (hx : Measurable X) (hy : Integrable Y μ) :
    Integrable (fun z => phase (X z) * (Y z:ℂ)) μ :=
  hy.ofReal.bdd_mul (measurable_phase.comp hx).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_phase _).le)


theorem orthogonal [IsProbabilityMeasure μ] (hx : Measurable X)
    (hX : MemLp X 4 μ) (hY : MemLp Y 2 μ) (hy : ∫ z, Y z ∂μ = 0)
    (h : ∀ t : ℝ, (∫ z, phase (t * X z) * (Y z:ℂ) ∂μ) = 0) :
    ∫ z, X z * Y z ∂μ = 0 := by
  have hi := hY.integrable (by norm_num)
  have hj : Integrable (fun z => X z * Y z) μ :=
    (hX.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)).integrable_mul hY
  have hs : MemLp (fun z => |X z|^2) 2 μ := by
    have := Response.holder_four
    simp only [sq]
    exact hX.abs.mul hX.abs
  have hk : Integrable (fun z => |X z|^2 * |Y z|) μ := hs.integrable_mul hY.abs
  have hle (t : ℝ) (ht : 0 < t) :
      |∫ z, X z * Y z ∂μ| ≤ t * (3 * ∫ z, |X z|^2 * |Y z| ∂μ) := by
    have hl := phase_integrable_mul (measurable_const.mul hx) hi (X := fun z => t*X z)
    have hh : ‖∫ z, phase (t*X z) * (Y z:ℂ) - Y z -
        (I*t)*↑(X z*Y z) ∂μ‖ ≤ ∫ z, (3*t^2)*(|X z|^2*|Y z|) ∂μ := by
      apply norm_integral_le_of_norm_le (hk.const_mul _)
      refine ae_of_all _ fun z => ?_
      rw [show phase (t*X z) * (Y z:ℂ) - Y z - (I*t)*↑(X z*Y z) =
          (phase (t*X z)-1-I*↑(t*X z))*Y z by push_cast; ring,
        norm_mul,norm_real,Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_right (phase_second _) (abs_nonneg _)).trans
      rw [abs_mul,abs_of_pos ht]
      exact le_of_eq (by ring)
    have hu : Integrable (fun z => phase (t*X z) * (Y z:ℂ) - Y z) μ := hl.sub hi.ofReal
    have hv : Integrable (fun z => (I*t)*↑(X z*Y z)) μ := hj.ofReal.const_mul _
    have hw : Integrable (fun z => (Y z:ℂ)) μ := hi.ofReal
    rw [integral_sub hu hv,
      integral_sub hl hw,h,integral_complex_ofReal,hy,ofReal_zero,sub_zero,
      integral_const_mul,integral_complex_ofReal,zero_sub,norm_neg,norm_mul,norm_mul,
      norm_I,one_mul,norm_real,norm_real,Real.norm_eq_abs,abs_of_pos ht,Real.norm_eq_abs,
      integral_const_mul] at hh
    apply le_of_mul_le_mul_left _ ht
    linarith only [hh]
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  let B := 3 * ∫ z, |X z|^2 * |Y z| ∂μ
  have ht : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).mul_const B
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht using hle t ht

end
end KPZ.Mixing
