module

public import KPZ.LaguerreEdge.Mesh
public import KPZ.LaguerreEdge.Uniform

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre Real Set

private theorem integral_bound {F : ℝ → ℝ} {t c C : ℝ} (hc : 0 < c)
    (h : ∀ r : ℝ, 0 ≤ r → c^2 * |F (t + 2*c*r)| ≤ C * exp (-2*r)) :
    |(∫ v in Ioi t, F v) / (2/c)| ≤ C / 2 := by
  have hi := (integrableOn_exp_mul_Ioi (show -c⁻¹ < 0 by simpa) t).integrable.const_mul
    (C * exp (c⁻¹*t))
  have hb : ∀ᵐ v ∂volume.restrict (Ioi t),
      ‖c^2 * F v‖ ≤ C * exp (c⁻¹*t) * exp (-c⁻¹ * v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' := (mem_Ioi.mp hv).le
    have hf := h ((v-t)/(2*c)) (div_nonneg (sub_nonneg.mpr hv') (by positivity))
    rw [show t + 2*c*((v-t)/(2*c)) = v by field_simp; ring] at hf
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < c^2), mul_assoc, ← exp_add]
    rw [show c⁻¹*t + -c⁻¹*v = -2*((v-t)/(2*c)) by field_simp; ring]
    exact hf
  have hi' := norm_integral_le_of_norm_le hi (f := fun v => c^2 * F v) hb
  rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi
    (show -c⁻¹ < 0 by simpa), Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < c^2)]
    at hi'
  have he : C * exp (c⁻¹*t) * (-exp (-c⁻¹*t) / -c⁻¹) = C*c := by
    rw [neg_mul, exp_neg]
    field_simp
  rw [he] at hi'
  rw [abs_div, abs_of_pos (by positivity : 0 < 2/c)]
  field_simp
  apply (mul_le_mul_iff_right₀ hc).1
  linarith

private theorem tail_bound {m : ℕ} {s C : ℝ} (hm : 0 < m)
    (h : ∀ k ≤ 2*m, ∀ r : ℝ, 0 ≤ r →
      c m * |phi k (2 * Triangle.threshold m s + 2 * c m * r)| ≤ C * exp (-offset m k - r))
    {i j : ℕ} (hi : i ≤ 2*m) (hj : j ≤ 2*m) :
    |tail (Triangle.threshold m s) i j / delta m| ≤
      C^2 * exp (-offset m i - offset m j) / 2 := by
  apply integral_bound (c_pos hm)
  intro r hr
  have h' := mul_le_mul (h i hi r hr) (h j hj r hr)
    (mul_nonneg (c_pos hm).le (abs_nonneg _))
    ((mul_nonneg (c_pos hm).le (abs_nonneg _)).trans (h i hi r hr))
  rw [mul_mul_mul_comm, mul_mul_mul_comm C, ← exp_add] at h'
  rw [abs_mul, pow_two, mul_assoc _ (exp _) (exp _), ← exp_add, pow_two]
  convert h' using 3
  ring

theorem tail_decay (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ⌊x / delta m⌋₊ < m → ⌊y / delta m⌋₊ < m →
      |tail (Triangle.threshold m s) (row m x) (row m y) / delta m| ≤
        C * exp (-x-y) * exp (-(2 * (delta m * m))) := by
  obtain ⟨C,hC,h⟩ := uniform s
  refine ⟨C^2 / 2, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with m h hm
  intro x y hx hy ha hb
  have hi := row_lt ha
  have hj := row_lt hb
  refine (tail_bound hm h (i := row m x) (j := row m y) (by omega) (by omega)).trans ?_
  rw [mul_assoc, ← exp_add, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  unfold offset
  linarith [(cell hx ha).1, (cell hy hb).1]

theorem tail_zero (s : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun m => tail (Triangle.threshold m s) (row m x) (row m y) / delta m)
      atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := tail_decay s
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (delta_mul_top.const_mul_atTop zero_lt_two)).const_mul (C * exp (-x-y))
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h, cell_eventually x, cell_eventually y] with m h ha hb
  exact h x y hx hy ha hb

end
end KPZ.LaguerreEdge
