module

public import KPZ.ClockPath.Process
public import KPZ.Theorem

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

private def third (n : ℕ) (ω : Slice) := |fluctuation cubeScale n ω|^3 / (n:ℝ)^2

private theorem third_nn (n : ℕ) (ω : Slice) : 0 ≤ third n ω := by
  unfold third
  positivity

private theorem third_int (n : ℕ) : Integrable (third n) (clocks n) := by
  have h := fluctuation_absolute_integrable cubeScale n (by norm_num : (0:ℝ) ≤ 3)
  simp only [rpow_ofNat] at h
  exact h.div_const _

private theorem third_sum : Summable (fun n : ℕ => ∫ ω, third n ω ∂clocks n) := by
  obtain ⟨a,ha,_,_,hm,_⟩ := flat_asymptotics
  have h := (hm 3 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  simp only [rpow_ofNat] at h
  obtain ⟨C,hC⟩ := h.bddAbove_range
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (third_nn n)) _
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ))).mul_left C)
  intro n
  unfold third
  rw [integral_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hC ⟨n,rfl⟩) (by positivity)

theorem summable_errors (i : ℤ) :
    ∀ᵐ ξ ∂process, Summable (fun n : ℕ => |(H i n ξ : ℝ)/(n:ℝ) - speed|^3) := by
  let f := fun (n : ℕ) (ξ : Timeline) => ENNReal.ofReal (third n (view i n ξ))
  have hm (n : ℕ) : Measurable (f n) := by
    have hv := (view_law i n).measurable
    unfold f third
    fun_prop
  have he (n : ℕ) : (∫⁻ ξ, f n ξ ∂process) =
      ENNReal.ofReal (∫ ω, third n ω ∂clocks n) := by
    rw [ofReal_integral_eq_lintegral_ofReal (third_int n) (Eventually.of_forall (third_nn n))]
    exact (view_law i n).lintegral_comp (f := fun ω => ENNReal.ofReal (third n ω))
      (by unfold third; fun_prop)
  have h : ∀ᵐ ξ ∂process, ∑' n, f n ξ < ∞ := by
    apply ae_lt_top (Measurable.tsum hm)
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    simp_rw [he]
    exact third_sum.tsum_ofReal_ne_top
  filter_upwards [h] with ξ hξ
  refine (ENNReal.summable_toReal hξ.ne).congr_atTop ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := cubeScale_pos (show 0 < (n:ℝ≥0) by positivity)
  rw [show f n ξ = ENNReal.ofReal (third n (view i n ξ)) from rfl,
    ENNReal.toReal_ofReal (third_nn n _),third,fluctuation,height_view,abs_div,div_pow,
    abs_of_pos hs,cubeScale_cube,NNReal.coe_natCast,
    show (H i n ξ : ℝ)/(n:ℝ) - speed = ((H i n ξ : ℝ) - speed*n)/n by field_simp,
    abs_div,div_pow,abs_of_pos hn',div_div]
  ring

theorem strong_law_nat (i : ℤ) : ∀ᵐ ξ ∂process,
    Tendsto (fun n : ℕ => (H i n ξ : ℝ)/(n:ℝ)) atTop (𝓝 speed) := by
  filter_upwards [summable_errors i] with ξ h
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := h.tendsto_atTop_zero.rpow_const (p := (1/3:ℝ)) (Or.inr (by norm_num))
  rw [zero_rpow (by norm_num)] at ht
  refine ht.congr fun n => ?_
  rw [Real.dist_eq,← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num

private theorem interpolate (F : ℝ → ℝ) (hm : Monotone F)
    (h : Tendsto (fun n : ℕ => F n / (n:ℝ)) atTop (𝓝 speed)) :
    Tendsto (fun t : ℝ => F t / t) atTop (𝓝 speed) := by
  have aux {g : ℝ → ℕ} (hg : Tendsto g atTop atTop)
      (ht : Tendsto (fun t => (g t:ℝ)/t) atTop (𝓝 1)) :
      Tendsto (fun t => F (g t) / t) atTop (𝓝 speed) := by
    have hh := (h.comp hg).mul ht
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with t he
    change F (g t) / (g t:ℝ) * (g t / t) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (aux tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (aux tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (hm (Nat.floor_le ht)) ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (hm (Nat.le_ceil t)) ht

theorem strong_law : ∀ᵐ ξ ∂process, ∀ i : ℤ,
    Tendsto (fun t : ℝ => (H i t ξ : ℝ)/t) atTop (𝓝 speed) := by
  filter_upwards [dynamics_ae,ae_all_iff.mpr strong_law_nat] with ξ hd h i
  exact interpolate (fun t => (H i t ξ : ℝ))
    (fun _ _ he => Nat.cast_le.mpr (hd.monotone i he)) (h i)

end
end KPZ.ClockPath
