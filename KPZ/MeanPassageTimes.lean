module

public import KPZ.Shape
public import KPZ.HittingTime

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology Set
open scoped NNReal
noncomputable section

theorem mu_le_radius (x : ℤ) (k : ℕ) : mu x k ≤ radius x k := by
  unfold radius
  push_cast
  linarith [mu_upper x k]

theorem passage_concentration {c : ℝ} (hc : c ≤ 1/4) (x : ℤ) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (hittingLaw x k).real {t | u ≤ |t - mu x k|} ≤
      2 * exp (-(c*u^2) / (radius x k + u)) := by
  apply (hitting_concentration x k hu).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_monotone
  rcases hu.eq_or_lt with h|h
  · simp [← h]
  rw [neg_div,neg_div,neg_le_neg_iff,← div_div]
  have hp := add_pos_of_nonneg_of_pos (mu_nonneg x k) h
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ u^2 / 4) hp
    (add_le_add (mu_le_radius x k) le_rfl))
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]) (by positivity)

/-- Theorem 2.1, with the passage-time law specified by its arrival probabilities. -/
theorem mean_passage_times :
    ∃ c : ℝ, 0 < c ∧
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.2} (fun p => shape p.1 p.2) ∧
    (∀ x, MonotoneOn (shape x) (Ici 0)) ∧
    (∀ x y : ℝ, 0 ≤ y → shape (-x) y = shape x y) ∧
    (∀ x y z : ℝ, 0 ≤ y → 0 ≤ z → shape (z*x) (z*y) = z * shape x y) ∧
    (∀ x, shape x 0 = |x|) ∧
    (∀ x y : ℝ, 0 ≤ y → c*(|x|+y) ≤ shape x y ∧ shape x y ≤ |x|+y) ∧
    ∀ (x : ℤ) (k : ℕ),
      (∀ t : ℝ≥0, hittingLaw x k (Iic (t : ℝ)) = clocks t {ω | (point x k).arrived ω}) ∧
      Integrable id (hittingLaw x k) ∧
      (∫ t, t ∂hittingLaw x k) = mu x k ∧
      0 ≤ mu x k - shape x k ∧
      mu x k - shape x k ≤ 4160 * √((radius x k : ℝ) * log (2 * (radius x k : ℝ))) ∧
      ∀ u : ℝ, 0 ≤ u → (hittingLaw x k).real {t | u ≤ |t - mu x k|} ≤
        2 * exp (-(c*u^2) / (radius x k + u)) := by
  have hs := speed_pos
  refine ⟨min (1+speed)⁻¹ (1/4),by positivity,shape_convex,shape_mono,
    fun x _ hy => shape_even x hy,fun x _ _ hy hz => shape_smul x hy hz,shape_horizontal,?_,?_⟩
  · intro x y hy
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg (abs_nonneg x) hy)).trans
      (shape_lower x hy),shape_upper x hy⟩
  · intro x k
    exact ⟨hitting_by x k,hitting_integrable x k,hitting_mean x k,(mean_shape x k).1,
      (mean_shape x k).2,fun _ => passage_concentration (min_le_right _ _) x k⟩

end
end KPZ
