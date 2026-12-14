module

public import KPZ.MeshLower

@[expose] public section

namespace KPZ.Penalty

open Real Filter Topology
noncomputable section

theorem shape_comparison {q : ℝ} (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ u : ℝ, |u| ≤ q →
      |shape Λ u - profile u| ≤ C * √(meshError Λ) := by
  obtain ⟨A,hA,ha⟩ := shape_upper hq
  obtain ⟨B,hB,hb⟩ := shape_lower hq
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,meshRoot_bounds] with Λ hu hl he u h
  have h₁ := mul_le_mul_of_nonneg_left he.2.2 hA.le
  have h₂ := mul_nonneg hA.le (sqrt_nonneg (meshError Λ))
  have h₃ := mul_nonneg hB.le (sqrt_nonneg (meshError Λ))
  rw [abs_le]
  constructor <;> linarith [hu u h,hl u h]

theorem mesh_gap :
    ∀ᶠ Λ : ℕ in atTop, 1/200 ≤ deficit Λ (199/200) ∧
      ∀ u : ℝ, |u| ≤ 399/400 → 0 ≤ deficit Λ u ∧ deficit Λ u ≤ speed + 1 := by
  obtain ⟨C,_,h⟩ := shape_comparison (by norm_num : (399:ℝ)/400 < 1)
  have ht := meshError_zero.sqrt.const_mul C
  rw [sqrt_zero,mul_zero] at ht
  filter_upwards [h,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2000),
    eventually_ge_atTop 1] with Λ hΛ hs hn
  have h₀ := abs_le.mp ((hΛ 0 (by norm_num)).trans hs)
  rw [profile_zero] at h₀
  constructor
  · have h₁ := abs_le.mp ((hΛ (199/200) (by norm_num)).trans hs)
    have he := (profile_edge (by norm_num : |(199:ℝ)/200| ≤ 1)).trans_lt
      (tiltSpeed_one.trans_lt rate_log_lt)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 199/200)] at he
    unfold deficit v
    linarith [speed_lower_ten]
  intro u hu
  have h₁ : |u| ≤ 1 := hu.trans (by norm_num)
  refine ⟨deficit_nonneg hn (h₁.trans (one_le_pow₀ (by exact_mod_cast hn))),?_⟩
  have h₂ := abs_le.mp ((hΛ u hu).trans hs)
  unfold deficit v
  linarith [profile_nonneg h₁]

/-- Lemma 7.1. -/
theorem mesh_comparison (P : ℝ) {q : ℝ} (hq : q < 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ p : ℝ, |p| ≤ P →
      V Λ p ≤ tiltSpeed p + C * (log Λ / Λ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ u : ℝ, |u| ≤ q →
      |shape Λ u - profile u| ≤ C * √(log Λ / Λ)) ∧
    (∀ᶠ Λ : ℕ in atTop, 1/200 ≤ deficit Λ (199/200) ∧
      ∀ u : ℝ, |u| ≤ 399/400 → 0 ≤ deficit Λ u ∧ deficit Λ u ≤ speed + 1) :=
  ⟨V_upper P,shape_comparison hq,mesh_gap⟩

end
end KPZ.Penalty
