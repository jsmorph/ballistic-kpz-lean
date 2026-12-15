module

public import KPZ.Brownian.Boxes

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {M Y : Ω → ℝ}

private theorem slope_bound {h : ℝ} (hh : 0 < h) (m y : ℝ) :
    |(max h m * y - max 0 m * y)/h| ≤ |y| := by
  rw [← sub_mul, abs_div, abs_of_pos hh, abs_mul, div_le_iff₀ hh, mul_comm |y|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  grind

theorem threshold (hm : Measurable M) (hY : Measurable Y) (hy : Integrable Y μ)
    (hi : ∀ s, Integrable (fun x => max s (M x) * Y x) μ)
    (hz : ∀ s, (∫ x, max s (M x) * Y x ∂μ) = 0) :
    ∫ x in {x | M x ≤ 0}, Y x ∂μ = 0 := by
  let h : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hp (n) : 0 < h n := by unfold h; positivity
  have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun n x => (max (h n) (M x) * Y x - max 0 (M x) * Y x)/h n
  have hF (n) : (∫ x, F n x ∂μ) = 0 := by
    unfold F
    rw [integral_div, integral_sub (hi _) (hi _), hz, hz, sub_self, zero_div]
  have hs : MeasurableSet {x | M x ≤ 0} := measurableSet_le hm measurable_const
  rw [← integral_indicator hs]
  apply tendsto_nhds_unique _ (show Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0)
    from tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hF n).symm))
  apply tendsto_integral_of_dominated_convergence (fun x => |Y x|) _ hy.abs
  · exact fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact slope_bound (hp n) _ _
  · filter_upwards with x
    by_cases hx : M x ≤ 0
    · apply tendsto_const_nhds.congr'
      filter_upwards with n
      simp [F,hx,max_eq_left (hx.trans (hp n).le),
        mul_div_cancel_left₀ _ (hp n).ne']
    · apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (gt_mem_nhds (lt_of_not_ge hx))] with n hn
      simp [F,hx,max_eq_right hn.le,max_eq_right (lt_of_not_ge hx).le]
  · intro n
    unfold F
    exact (show Measurable _ by fun_prop).aestronglyMeasurable

end
end KPZ.Brownian
