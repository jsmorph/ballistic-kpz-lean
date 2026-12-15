module

public import KPZ.LaguerreEdge.Scales

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre ProbabilityTheory Real

private theorem fixed_degree (k : ℕ) :
    ∀ᶠ v : ℝ in atTop, |phi k v| ≤ exp (-v/4) := by
  have h : Tendsto (fun v : ℝ => exp (-v/4) * laguerrePoly 0 k v) atTop (𝓝 0) := by
    simp_rw [laguerrePoly_def, Finset.mul_sum]
    have he : (0:ℝ) = ∑ _ ∈ Finset.range (k+1), (0:ℝ) := by simp
    conv_rhs => rw [he]
    apply tendsto_finsetSum
    intro j _
    have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))).const_mul
      ((-1:ℝ)^j * (Nat.choose (k+0) (k-j) : ℝ) * 4^j / (j.factorial:ℝ))
    rw [mul_zero] at ht
    refine ht.congr fun v => ?_
    simp only [Function.comp_apply, id_eq, div_pow, ← neg_div]
    have : (j.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have he := h.abs
  rw [abs_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with v h
  rw [phi_eq, p, abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  calc
    _ = exp (-v/4) * |exp (-v/4) * laguerrePoly 0 k v| := by
      rw [abs_mul, abs_of_pos (exp_pos _), ← mul_assoc, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le h.le

private theorem threshold_lower (s : ℝ) :
    ∀ᶠ m : ℕ in atTop, c m ^ 2 + c m ≤ 2 * Triangle.threshold m s / 4 := by
  filter_upwards [c_top.eventually_ge_atTop (5 + |s|)] with m h
  have hc : 0 ≤ c m := by linarith [abs_nonneg s]
  have h' : 2*c m + 2 ≤ c m^2 + s := by
    nlinarith [neg_le_abs s, abs_nonneg s]
  change c m ^ 2 + c m ≤ 2 * (4*m + s * c m) / 4
  rw [← c_cube m]
  linarith [mul_le_mul_of_nonneg_right h' hc]

theorem fixed_bound (s : ℝ) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k < N, ∀ r : ℝ, 0 ≤ r →
      c m * |phi k (2 * Triangle.threshold m s + 2 * c m * r)| ≤ exp (-offset m k - r) := by
  have h : ∀ᶠ v : ℝ in atTop, ∀ k ∈ Finset.range N, |phi k v| ≤ exp (-v/4) :=
    (Finset.eventually_all _).2 fun k _ => fixed_degree k
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 h
  filter_upwards [threshold_lower s, c_top.eventually_ge_atTop v₀, c_top.eventually_ge_atTop 2,
    eventually_gt_atTop 0] with m ht hv hc hm
  intro k hk r hr
  have hm' := c_pos hm
  have hX : offset m k ≤ c m^2 := by
    unfold offset
    linarith [delta_mul hm, mul_nonneg (delta_pos hm).le (show (0:ℝ) ≤ k by positivity)]
  let v := 2 * Triangle.threshold m s + 2 * c m * r
  have hl : c m + offset m k + r ≤ v/4 := by
    unfold v
    nlinarith
  have hv' : v₀ ≤ v := by
    unfold v
    nlinarith [sq_nonneg (c m)]
  calc
    c m * |phi k v| ≤ exp (c m) * exp (-v/4) :=
      mul_le_mul (by linarith [add_one_le_exp (c m)]) (hv₀ v hv' k (Finset.mem_range.2 hk))
        (abs_nonneg _) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

end
end KPZ.LaguerreEdge
