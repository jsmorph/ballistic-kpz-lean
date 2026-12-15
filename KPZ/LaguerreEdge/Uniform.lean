module

public import KPZ.LaguerreEdge.Fixed

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre ProbabilityTheory Real

private theorem lower_input {s r : ℝ} {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ 2*m)
    (hd : 2*(1+|s|) ≤ delta m * m) (hr : 0 ≤ r) :
    offset m k + r + c m / size k - 2*(1+|s|) ≤ input m k (s+r) := by
  have hs := size_pos hk
  have hf : 1 ≤ c m / size k := (one_le_div hs).2 (size_le hk hkm)
  have hx := offset_nonneg hm hkm
  unfold input
  rcases le_total (c m / size k) 2 with h | h
  · have hl := mul_le_mul_of_nonneg_right hf (add_nonneg hx hr)
    have hf' := mul_le_mul_of_nonneg_left (neg_le_abs s) (zero_le_one.trans hf)
    linarith [mul_le_mul_of_nonneg_right h (abs_nonneg s)]
  · have h' := (le_div_iff₀ hs).1 h
    have hc := (pow_le_pow_iff_left₀ (by positivity) (c_pos hm).le
      (by decide : 3 ≠ 0)).2 h'
    rw [mul_pow, size_cube, c_cube] at hc
    have hd' : 2*(1+|s|) ≤ offset m k :=
      hd.trans (mul_le_mul_of_nonneg_left (by linarith [(show 0 ≤ (k:ℝ) by positivity)])
        (delta_pos hm).le)
    have hl := mul_le_mul_of_nonneg_right h (show 0 ≤ offset m k + s + r - 1 by
      linarith [neg_le_abs s, abs_nonneg s])
    linarith [neg_le_abs s, abs_nonneg s]

private theorem large_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ k ≥ N, k ≤ 2*m → ∀ r : ℝ, 0 ≤ r →
      c m * |phi k (2 * Triangle.threshold m s + 2 * c m * r)| ≤ C * exp (-offset m k - r) := by
  let H := 2*(1+|s|)
  obtain ⟨C,hC,N,hN⟩ := uniform_exp_bound_laguerrePhi_self (k := id) (d := fun _ => 0)
    zero_lt_one tendsto_id (ratio tendsto_id) (-H) zero_lt_one
  refine ⟨C * exp H, by positivity, N+1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, delta_mul_top.eventually_ge_atTop H] with m hm hd
  intro k hk hkm r hr
  have hk' : 0 < k := by omega
  have hs := size_pos hk'
  have hc := c_pos hm
  have hu := lower_input hm hk' hkm hd hr
  have hu' : -H ≤ input m k (s+r) := by
    unfold H
    linarith [offset_nonneg hm hkm, show 0 ≤ c m / size k by positivity]
  have h := hN k (by omega) _ hu'
  simp only [id_eq, normalizer hk', argument hm hk' s r, neg_mul, one_mul,
    abs_mul, abs_of_pos hs] at h
  let v := 2 * Triangle.threshold m s + 2 * c m * r
  calc
    c m * |phi k v| = c m / size k * (size k * |laguerrePhi 0 k v|) := by
      rw [phi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      field_simp
    _ ≤ exp (c m / size k) * (C * exp (-input m k (s+r))) :=
      mul_le_mul (by linarith [add_one_le_exp (c m / size k)]) h (by positivity) (exp_pos _).le
    _ = C * exp (c m / size k + -input m k (s+r)) := by rw [exp_add]; ring
    _ ≤ C * exp (H + (-offset m k - r)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (by unfold H; linarith)) hC.le
    _ = _ := by rw [exp_add]; ring

/-- An estimate simultaneous in the degree and the distance beyond the threshold. -/
theorem uniform (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ k ≤ 2*m, ∀ r : ℝ, 0 ≤ r →
      c m * |phi k (2 * Triangle.threshold m s + 2 * c m * r)| ≤ C * exp (-offset m k - r) := by
  obtain ⟨C,hC,N,hN⟩ := large_bound s
  refine ⟨max 1 C, by positivity, ?_⟩
  filter_upwards [hN, fixed_bound s N] with m hlarge hsmall
  intro k hk r hr
  rcases lt_or_ge k N with h|h
  · exact (hsmall k h r hr).trans (le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _))
  exact (hlarge k h hk r hr).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

end
end KPZ.LaguerreEdge
