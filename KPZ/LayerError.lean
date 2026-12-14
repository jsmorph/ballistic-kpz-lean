module

public import KPZ.Differences
public import KPZ.Penalty.Mean
public import KPZ.Vertical
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
noncomputable section

variable {n Λ : ℕ}

/-- Largest absolute error over reachable sites in a block of n layers. -/
def maxError (Λ : ℕ) {n : ℕ} : Block n → ℝ :=
  (window 0 n).sup' ⟨0,by simp⟩ (fun y z => |gain Λ z 0 y - mean Λ n y|)

theorem error_le (Λ : ℕ) (z : Block n) (y : ℤ) (hy : y.natAbs ≤ n) :
    |gain Λ z 0 y - mean Λ n y| ≤ maxError Λ z :=
  (Finset.le_sup' (s := window 0 n)
    (fun y (z : Block n) => |gain Λ z 0 y - mean Λ n y|) (b := y) (by simpa)) z

theorem maxError_nonneg (Λ : ℕ) (z : Block n) : 0 ≤ maxError Λ z :=
  (abs_nonneg _).trans (error_le Λ z 0 (by simp))

theorem error_attained (Λ : ℕ) (z : Block n) :
    ∃ y ∈ window 0 n, maxError Λ z = |gain Λ z 0 y - mean Λ n y| := by
  unfold maxError
  erw [Finset.sup'_apply]
  exact Finset.exists_mem_eq_sup' _ _

theorem error_bound (Λ : ℕ) (z : Block n) (y : ℤ) :
    |gain Λ z 0 y - mean Λ n y| ≤ (1+Λ)*n := by
  obtain ⟨h₁,h₂⟩ := gain_bounds Λ z 0 y
  obtain ⟨h₃,h₄⟩ := mean_bounds Λ n y
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem maxError_bound (Λ : ℕ) (z : Block n) : |maxError Λ z| ≤ (1+Λ)*n := by
  obtain ⟨y,_,hy⟩ := error_attained Λ z
  rw [hy,abs_abs]
  exact error_bound Λ z y

@[fun_prop] theorem measurable_maxError (Λ n : ℕ) :
    Measurable (maxError Λ (n := n)) := by
  exact Finset.measurable_sup' _ (fun y _ =>
    continuous_abs.measurable.comp ((measurable_gain Λ n 0 y).sub measurable_const))

theorem maxError_integrable (Λ n : ℕ) : Integrable (maxError Λ) (law Λ n) := by
  exact Integrable.of_bound (measurable_maxError Λ n).aestronglyMeasurable ((1+(Λ:ℝ))*n)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact maxError_bound Λ z)

theorem gain_exp_bound (Λ n : ℕ) (y : ℤ) (t : ℝ) :
    ∫ z, exp (t * |gain Λ z 0 y - mean Λ n y|) ∂law Λ n ≤
      2 * exp (n * (1+(Λ:ℝ))^2 * t^2 / 2) := by
  apply absolute_differences (layer Λ) (by positivity) t (measurable_gain Λ n 0 y)
    (B := (1+(Λ:ℝ))*n)
  · intro z
    obtain ⟨h₁,h₂⟩ := gain_bounds Λ z 0 y
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],
      by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Λ) (Nat.cast_nonneg (α := ℝ) n)]⟩
  · exact fun i _ _ h => gain_change i h Λ 0 y

theorem maxError_exp_bound (Λ n : ℕ) (t : ℝ) :
    ∫ z, exp (t * maxError Λ z) ∂law Λ n ≤
      ((2*(n:ℝ)+1)*2) * exp (n * (1+(Λ:ℝ))^2 * t^2 / 2) := by
  let F := fun y (z : Block n) => exp (t * |gain Λ z 0 y - mean Λ n y|)
  have hi (y : ℤ) (_ : y ∈ window 0 n) : Integrable (F y) (law Λ n) :=
    integral_exp_bound (continuous_abs.measurable.comp
      ((measurable_gain Λ n 0 y).sub measurable_const))
      (B := (1+(Λ:ℝ))*n) (fun z => by
        simp only [Function.comp_apply,Pi.sub_apply,abs_abs]
        exact error_bound Λ z y) _ t
  have hb (z : Block n) : exp (t * maxError Λ z) ≤ ∑ y ∈ window 0 n, F y z := by
    obtain ⟨y,hy,e⟩ := error_attained Λ z
    rw [e]
    exact Finset.single_le_sum (f := fun y => F y z) (fun _ _ => (exp_pos _).le) hy
  refine (integral_mono (integral_exp_bound (measurable_maxError Λ n) (maxError_bound Λ)
    (law Λ n) t) (integrable_finsetSum _ hi) hb).trans ?_
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum fun y _ => gain_exp_bound Λ n y t).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,window_card]
  push_cast
  exact le_of_eq (mul_assoc _ _ _).symm


theorem maxError_mean_bound (Λ : ℕ) {n : ℕ} (hn : 0 < n) :
    ∫ z, maxError Λ z ∂law Λ n ≤ √(2*n*(1+(Λ:ℝ))^2 * log (6*n)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let S := (n:ℝ) * (1+(Λ:ℝ))^2
  have hp : 0 < S := by unfold S; positivity
  let M := ∫ z, maxError Λ z ∂law Λ n
  let t := M / S
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) ((maxError_integrable Λ n).const_mul t)
    (integral_exp_bound (measurable_maxError Λ n) (maxError_bound Λ) (law Λ n) t)
  rw [integral_const_mul] at h
  have h' : exp (t * M) ≤ exp (log (6*n) + S*t^2/2) := by
    rw [exp_add,exp_log (by positivity)]
    exact (h.trans (maxError_exp_bound Λ n t)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
  have he : M^2 / (2*S) ≤ log (6*n) := by
    have he' : M^2 / (2*S) = t*M - S*t^2/2 := by
      unfold t
      field_simp
      ring
    rw [he',sub_le_iff_le_add]
    exact exp_le_exp.mp h'
  apply le_sqrt_of_sq_le
  rw [mul_assoc 2, mul_comm (2 * _)]
  exact (div_le_iff₀ (by positivity : 0 < 2*S)).mp he

theorem maxError_sublinear (Λ : ℕ) :
    Tendsto (fun n : ℕ => (∫ z, maxError Λ z ∂law Λ n) / n) atTop (𝓝 0) := by
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 6))).const_mul
      (12*(1+(Λ:ℝ))^2)
  simp only [Function.comp_apply,id_eq,mul_zero] at h
  have h' := h.sqrt
  rw [sqrt_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (integral_nonneg (maxError_nonneg Λ))
      (Nat.cast_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_trans (div_le_div_of_nonneg_right (maxError_mean_bound Λ hn) (Nat.cast_nonneg n))
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : 12*(1+(Λ:ℝ))^2 * (log (6*n) / (6*n)) =
      2*n*(1+(Λ:ℝ))^2 * log (6*n) / (n:ℝ)^2 := by
    field_simp
    ring
  rw [he,sqrt_div (by exact mul_nonneg (by positivity) (log_nonneg (by linarith))),
    sqrt_sq (Nat.cast_nonneg _)]

end
end KPZ.Penalty
