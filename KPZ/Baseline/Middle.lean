module

public import KPZ.Baseline.Small

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance

variable {t : ℝ≥0} {a b q u C : ℝ} {x : ℤ} {k : ℕ}

def location (t : ℝ≥0) (x : ℤ) := speed*t - shapeCost t 0 x

theorem shape_tail (ha : a < 1) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ a*t → ∀ u : ℝ,
      (t:ℝ)^(1/200:ℝ) ≤ u → u ≤ √(t:ℝ) →
      Except (clocks t) (6*residual u)
        fun ω => |score0 0 x ω - location t x| ≤ u*√(t:ℝ) := by
  have hc := cone_gaussian (le_refl (0:ℝ)) ha (by norm_num : (1/2:ℝ) < 0.501)
    (by norm_num : (1/4:ℝ)+1/2 < 1)
  filter_upwards [hc,eventually_ge_atTop 1] with t h ht x hx u hu hu'
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hu₀ := (one_le_rpow ht' (by norm_num)).trans hu
  have h₁ : √u ≤ (t:ℝ)^(1/4:ℝ) := by
    apply (sqrt_le_sqrt hu').trans_eq
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul t.coe_nonneg]
    norm_num
  have h₂ : √u*(t:ℝ)^(0.501:ℝ) ≤ u*√(t:ℝ) := by
    have he : (t:ℝ)^(0.501:ℝ) ≤ √u*√(t:ℝ) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hu) (sqrt_nonneg _))
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul t.coe_nonneg,← rpow_add ht₀]
      exact rpow_le_rpow_of_exponent_le ht' (by norm_num)
    apply (mul_le_mul_of_nonneg_left he (sqrt_nonneg u)).trans_eq
    rw [← mul_assoc,mul_self_sqrt (zero_le_one.trans hu₀)]
  specialize h _ (one_le_sqrt.mpr hu₀) h₁
  rw [mul_zero,zero_add,mul_one,sq_sqrt (zero_le_one.trans hu₀)] at h
  have he : Except (clocks t) (6*residual u)
      (ConeAccurate t 0 a (√u*(t:ℝ)^(0.501:ℝ))) :=
    h.trans (mul_le_mul_of_nonneg_left (exp_monotone (by linarith : -u ≤ -u/24)) (by norm_num))
  apply he.imp
  intro ω hw
  have hp := (hw 0 x (by simp) (by rwa [Int.cast_zero,sub_zero,abs_div,abs_of_pos ht₀,
    div_le_iff₀ ht₀])).mono h₂
  rw [location,abs_sub_comm,show speed*↑t-shapeCost t 0 x-score0 0 x ω =
      Q0 t 0 x ω-shapeCost t 0 x by unfold Q0;ring]
  exact (AccuratePair.iff.mp hp).2

theorem intersection {P Q : Slice → Prop} (hp : Except (clocks t) (6*residual u) P)
    (hq : Except (clocks t) (6*residual u) Q) (hu : 300 ≤ u) : ∃ ω, P ω ∧ Q ω := by
  by_contra h
  have he := hp.and hq
  unfold Comparison.Endpoint.Except at he
  have he' : {ω : Slice | ¬ (P ω ∧ Q ω)} = Set.univ :=
    Set.eq_univ_of_forall fun ω hh => h ⟨ω,hh⟩
  rw [he',probReal_univ] at he
  have hh : 12 < exp (u/24) := by linarith [add_one_le_exp (u/24)]
  have hv : 12 * residual u < 1 := by
    rw [residual,neg_div,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
    linarith
  linarith

end
end KPZ.Baseline
