module

public import KPZ.MeshTilt
public import KPZ.Penalty.Shape

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
noncomputable section

variable {Λ n : ℕ} {q : ℝ}

/-- The maximal tilted mean already has the limiting speed of the tilted maximum. -/
theorem bestMean_speed (hΛ : 0 < Λ) (p : ℝ) :
    Tendsto (fun n : ℕ => bestMean Λ n p / (n*(tau Λ:ℝ))) atTop (𝓝 (V Λ p)) := by
  obtain ⟨b,ht,hb⟩ := bestMean_limit Λ p
  have hτ := tau_real_pos hΛ
  have hl := ht.div_const (tau Λ:ℝ)
  simp only [div_div] at hl
  have he : b/(tau Λ:ℝ) = V Λ p := by
    apply le_antisymm
    · apply le_of_tendsto hl
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨x,hx,h⟩ := bestMean_attained Λ n p
      rw [div_le_iff₀ (by positivity),h]
      exact mean_le_V hΛ p hx
    apply V_le_of_mean hΛ
    intro n hn x hx
    apply (mean_le_best Λ p hx).trans
    rw [mul_comm (n:ℝ),← mul_assoc,div_mul_cancel₀ _ hτ.ne']
    exact hb n hn
  rwa [he] at hl

theorem mesh_speed (hΛ : 0 < Λ) (p : ℝ) :
    Tendsto (fun n : ℕ =>
      ∫ z, |tilt Λ z 0 p / (n*(tau Λ:ℝ)) - V Λ p| ∂law Λ n) atTop (𝓝 0) := by
  apply normalized_L1 (a := fun n => bestMean Λ n p) (F := fun _ z => tilt Λ z 0 p)
    (b := fun _ => V Λ p) (fun _ => tilt_integrable _ _ _ _) (fun _ z => tilt_error Λ z p)
  simpa using (bestMean_speed hΛ p).sub_const (V Λ p)

theorem error_all (Λ : ℕ) (z : Block n) (y : ℤ) :
    |gain Λ z 0 y - mean Λ n y| ≤ maxError Λ z := by
  by_cases h : y.natAbs ≤ n
  · exact error_le Λ z y h
  have h' : ¬ (y-0).natAbs ≤ n := by simpa only [sub_zero] using h
  simpa only [mean,gain_unreachable Λ _ h',integral_zero,sub_zero,abs_zero]
    using maxError_nonneg Λ z

theorem mesh_interior (hΛ : 0 < Λ) (hq : q < (Λ:ℝ)^10)
    (x : ℕ → ℤ) (hx : ∀ᶠ n : ℕ in atTop, |(x n:ℝ)| ≤ q*(n*(tau Λ:ℝ))) :
    Tendsto (fun n : ℕ => ∫ z, |gain Λ z 0 (x n) / (n*(tau Λ:ℝ)) -
      shape Λ ((x n:ℝ)/(n*(tau Λ:ℝ)))| ∂law Λ n) atTop (𝓝 0) := by
  apply normalized_L1 (a := fun n => mean Λ n (x n)) (F := fun n z => gain Λ z 0 (x n))
    (b := fun n => shape Λ ((x n:ℝ)/(n*(tau Λ:ℝ)))) (fun _ => gain_integrable _ _ _ _)
    (fun n z => error_all Λ z (x n))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx, mean_uniform hΛ hq (half_pos hε)] with n hn he
  rw [Real.dist_eq,sub_zero]
  exact (he _ hn).trans_lt (half_lt_self hε)

theorem mesh_interior_probability (hΛ : 0 < Λ) (hq : q < (Λ:ℝ)^10)
    (x : ℕ → ℤ) (hx : ∀ᶠ n : ℕ in atTop, |(x n:ℝ)| ≤ q*(n*(tau Λ:ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (law Λ n).real {z | ε ≤ |gain Λ z 0 (x n) / (n*(tau Λ:ℝ)) -
      shape Λ ((x n:ℝ)/(n*(tau Λ:ℝ)))|}) atTop (𝓝 0) := by
  have h := (mesh_interior hΛ hq x hx).div_const ε
  rw [zero_div] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  rw [le_div_iff₀ hε,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((((gain_integrable Λ 0 (x n) (law Λ n)).div_const _).sub (integrable_const _)).abs) ε

end
end KPZ.Penalty
