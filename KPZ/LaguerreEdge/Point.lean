module

public import KPZ.LaguerreEdge.Scales

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre ProbabilityTheory Real

variable {k : ℕ → ℕ} {d : ℝ}

theorem degree_top (hd : Tendsto (fun m => offset m (k m)) atTop (𝓝 d)) :
    Tendsto k atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0,
    delta_mul_top.eventually_ge_atTop (d+1),
    hd.eventually (gt_mem_nhds (show d < d+1 by linarith))] with m hnm hm h1 h2
  by_contra! h
  have h' : (k m:ℝ) ≤ (m:ℝ) := by exact_mod_cast h.le.trans hnm
  have hle : delta m * m ≤ offset m (k m) :=
    mul_le_mul_of_nonneg_left (by linarith) (delta_pos hm).le
  exact (h1.trans hle).not_gt h2

theorem factor_one (hd : Tendsto (fun m => offset m (k m)) atTop (𝓝 d)) :
    Tendsto (fun m => c m / size (k m)) atTop (𝓝 1) := by
  have he := (hd.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp c_top)).const_sub 1
  rw [sub_zero] at he
  have ht := (he.rpow_const (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ ((3:ℕ) : ℝ)⁻¹)).inv₀
    (by rw [Real.one_rpow]; exact one_ne_zero)
  rw [Real.one_rpow, inv_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (degree_top hd).eventually (eventually_gt_atTop 0)]
    with m hm hk
  have hc := c_pos hm
  have hs := size_pos hk
  have eq : 1 - offset m (k m) / c m ^ 2 = (size (k m) / c m)^3 := by
    rw [div_pow, size_cube]
    unfold offset delta
    field_simp
    linarith [c_cube m]
  change ((1 - offset m (k m) / c m ^ 2) ^ ((3:ℕ):ℝ)⁻¹)⁻¹ = _
  rw [eq, Real.pow_rpow_inv_natCast (div_nonneg hs.le hc.le) (by decide), inv_div]

theorem shifted_limit (hd : Tendsto (fun m => offset m (k m)) atTop (𝓝 d)) (s : ℝ) :
    Tendsto (fun m => c m * phi (k m) (2 * Triangle.threshold m s))
      atTop (𝓝 (airyAi (d+s))) := by
  have ht := degree_top hd
  have hf := factor_one hd
  have hu : Tendsto (fun m => input m (k m) s) atTop (𝓝 (d + s)) := by
    simpa only [one_mul, input] using hf.mul (hd.add_const s)
  have ha := hf.mul (tendsto_laguerrePhi_self (d := fun _ => 0) zero_lt_one ht (ratio ht) hu)
  rw [one_mul] at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with m hm hk
  have hs := size_pos hk
  have hv := argument hm hk s 0
  rw [add_zero, mul_zero, add_zero] at hv
  rw [normalizer hk, hv, phi]
  field_simp

end
end KPZ.LaguerreEdge
