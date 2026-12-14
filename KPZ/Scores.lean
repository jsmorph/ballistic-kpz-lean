module

public import KPZ.UniformScores

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real Topology
open scoped NNReal ENNReal
noncomputable section

theorem freeMean_rate :
    Tendsto (fun k : ℕ => freeMean k / k) atTop (𝓝 (1 / speed)) := by
  have h := lattice_limit 0 1
  simp only [Int.cast_zero,Nat.cast_one,mul_zero,mul_one,vertical_eq zero_le_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    refine le_trans ?_ (div_le_div_of_nonneg_right (free_speed k) (Nat.cast_nonneg k))
    exact le_of_eq (by field_simp)
  · exact Eventually.of_forall fun k =>
      div_le_div_of_nonneg_right (freeMean_le_mu 0 k) (Nat.cast_nonneg k)

theorem deficit_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t : ℝ) →
      0 ≤ speed * t - mean t ∧ speed * t - mean t ≤ C * shapeError t := by
  obtain ⟨C,hC,hl⟩ := free_lower zero_lt_one
  refine ⟨19*C,by positivity,fun t ht => ⟨sub_nonneg.mpr (mean_le_speed t),?_⟩⟩
  have hp : 0 < (t : ℝ) := by linarith
  have ht₁ : 1 ≤ (t : ℝ) := by linarith
  let b := speed*t - C * shapeError t
  let p := (clocks t).real {ω | (seed 0 ω : ℝ) < b}
  have hu : p ≤ C / (t : ℝ) := by
    simpa only [rpow_neg hp.le,rpow_one,div_eq_mul_inv] using hl t ht
  have hn : 0 ≤ p := measureReal_nonneg
  have hx : b * p ≤ 18 * C * shapeError t := by
    have hv := speed_pos
    calc
      _ ≤ speed * t * p :=
        mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hC.le (shapeError_pos ht₁).le)) hn
      _ ≤ speed * t * (C / t) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = speed * C := by field_simp
      _ ≤ 9 * C := mul_le_mul_of_nonneg_right speed_le_nine hC.le
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (shapeError_one_le ht₁) hC.le]
  have hm : b * (1-p) ≤ mean t := by
    have hs : MeasurableSet {ω | (seed 0 ω : ℝ) < b} :=
      measurableSet_lt (by fun_prop) measurable_const
    unfold p
    rw [← probReal_compl_eq_one_sub hs,show {ω | (seed 0 ω : ℝ) < b}ᶜ =
      {ω | b ≤ (seed 0 ω : ℝ)} by ext; simp]
    exact mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => Nat.cast_nonneg (α := ℝ) (seed 0 ω))
      (seed_integrable t 0) b
  unfold b at hx hm
  linarith

/-- Corollary 2.2.  The event of failure includes every infeasible endpoint in the interval. -/
theorem scores :
    speed = 1 / shape 0 1 ∧
    (∀ t : ℝ≥0, ∀ u : ℝ, 0 ≤ u →
      (clocks t).real {ω | speed*t + u ≤ seed 0 ω} ≤ exp (-(u^2) / (8*speed^2*(t+u)))) ∧
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t : ℝ) →
      (clocks t).real {ω | (seed 0 ω : ℝ) < speed*t - C * shapeError t} ≤ C * (t : ℝ)^(-A)) ∧
    (∀ q A : ℝ, q < 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t : ℝ) →
      (clocks t).real {ω | ∃ x : ℤ, |(x : ℝ)| ≤ q*t ∧
        ¬ ∃ k : ℕ, passageScore 0 x ω = ↑k ∧ |(k : ℝ) - t*profile (x/t)| ≤ C * shapeError t}
          ≤ C * (t : ℝ)^(-A)) ∧
    Tendsto (fun t : ℝ≥0 => ∫ ω, |(height 0 ω : ℝ)/t - speed| ∂clocks t) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℝ≥0 =>
      (clocks t).real {ω | ε ≤ |(height 0 ω : ℝ)/t - speed|}) atTop (𝓝 0)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 2 ≤ (t : ℝ) →
      0 ≤ speed * t - mean t ∧ speed * t - mean t ≤ C * shapeError t := by
  refine ⟨speed_eq,?_,fun _ => free_lower,fun _ _ => interior_scores,height_speed_L1,
    fun _ => height_speed_probability,deficit_upper⟩
  intro t u hu
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (free_upper t hu)).trans
    (ENNReal.toReal_ofReal (exp_pos _).le).le

end
end KPZ
