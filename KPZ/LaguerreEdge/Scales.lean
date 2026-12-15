module

public import KPZ.Laguerre.Mesh
public import KPZ.Laguerre.Polynomial
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreAiry

@[expose] public section

namespace KPZ.LaguerreEdge

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Laguerre ProbabilityTheory Real

variable {m k : ℕ}

def size (k : ℕ) := cubeScale (2*k)

theorem size_pos (hk : 0 < k) : 0 < size k :=
  cubeScale_pos (by positivity)

theorem size_cube (k : ℕ) : size k ^ 3 = 2*k := by
  simp [size, cubeScale_cube]

theorem c_cube (m : ℕ) : c m ^ 3 = 4*m := by
  norm_num [c, cubeScale_cube]

theorem c_top : Tendsto c atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((max a 0)^3)),
    eventually_gt_atTop 0] with m h hm
  refine (le_max_left a 0).trans ?_
  rw [← pow_le_pow_iff_left₀ (le_max_right a 0) (c_pos hm).le (by decide : 3 ≠ 0), c_cube]
  change (max a 0)^3 ≤ (m:ℝ) at h
  linarith [(show 0 ≤ (m:ℝ) by positivity)]

theorem delta_zero : Tendsto delta atTop (𝓝 0) := c_top.const_div_atTop 2

theorem delta_mul (hm : 0 < m) : delta m * m = c m ^ 2 / 2 := by
  have h := c_pos hm
  unfold delta
  field_simp
  linarith [c_cube m]

theorem delta_mul_top : Tendsto (fun m : ℕ => delta m * m) atTop atTop := by
  refine Tendsto.congr' ?_ (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp c_top).atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (delta_mul hm).symm

theorem size_le (hk : 0 < k) (hkm : k ≤ 2*m) : size k ≤ c m := by
  have hm : 0 < m := by omega
  rw [← pow_le_pow_iff_left₀ (size_pos hk).le (c_pos hm).le (by decide : 3 ≠ 0),
    size_cube, c_cube]
  have : (k:ℝ) ≤ 2*m := by exact_mod_cast hkm
  linarith

theorem center (k : ℕ) : edgeCenter k 0 = 4*k := by
  rw [edgeCenter_def, Nat.add_zero, ← two_mul, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem scale (hk : 0 < k) : edgeScale k 0 = 2 * size k := by
  have h := edgeScale_cube_mul_recCoeff (d := 0) hk
  rw [center, laguerreRecCoeff_def, Nat.add_zero, Real.sqrt_mul_self (by positivity)] at h
  rw [← pow_left_inj₀ (edgeScale_pos hk).le (mul_pos zero_lt_two (size_pos hk)).le
    (by decide : 3 ≠ 0), mul_pow, size_cube]
  apply mul_left_cancel₀ (by positivity : (k:ℝ) ≠ 0)
  rw [h]
  ring

theorem normalizer (hk : 0 < k) :
    (edgeCenter k 0 / edgeScale k 0) ^ (1 / 2 : ℝ) = size k := by
  have hs := size_pos hk
  rw [← sqrt_eq_rpow, center, scale hk]
  nth_rw 2 [← sqrt_sq hs.le]
  congr 1
  field_simp
  linarith [size_cube k]

def offset (m k : ℕ) : ℝ := delta m * (2 * (m:ℝ) - k)

theorem offset_nonneg (hm : 0 < m) (hk : k ≤ 2*m) : 0 ≤ offset m k :=
  mul_nonneg (delta_pos hm).le (sub_nonneg.mpr (by exact_mod_cast hk))

def input (m k : ℕ) (s : ℝ) := c m / size k * (offset m k + s)

theorem argument (hm : 0 < m) (hk : 0 < k) (s r : ℝ) :
    edgeCenter k 0 + edgeScale k 0 * input m k (s+r) =
      2 * Triangle.threshold m s + 2 * c m * r := by
  have hs := size_pos hk
  have hc := c_pos hm
  rw [center, scale hk]
  change 4*k + 2 * size k * (c m / size k *
    (2 / c m * (2*m-k) + (s+r))) = 2 * (4*m + s*c m) + 2 * c m * r
  field_simp
  ring

theorem ratio {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => (k n : ℝ) / ((k n + 0 : ℕ) : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  simp [hn.ne']

end
end KPZ.LaguerreEdge
