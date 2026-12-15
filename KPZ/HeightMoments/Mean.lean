module

public import KPZ.HeightMoments.Variance
public import KPZ.Response.BetaUpperGrowth

@[expose] public section

namespace KPZ.HeightMoments

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields ProbabilityTheory Real

private theorem quadratic {x q : ℝ} (hq : 0 < q) (hx : 2*q ≤ x) :
    1+x+q^2 ≤ exp x := by
  have h : 0 ≤ x/2+1 := by linarith
  have he := pow_le_pow_left₀ h (add_one_le_exp (x/2)) 2
  rw [sq (exp _),← exp_add,add_halves] at he
  linarith only [he,pow_le_pow_left₀ hq.le (show q ≤ x/2 by linarith) 2]

private theorem lower_mgf {q p : ℝ} {t : ℝ≥0} {X : Slice → ℝ}
    (h : ScoreRange X) (hq : 0 < q)
    (hp : p ≤ (clocks t).real {ω | speed*t+1*beta t ≤ score0 0 0 ω}) :
    1+2*q/beta t*((∫ ω, X ω ∂clocks t)-speed*t)+p*q^2 ≤ centeredMGF (2*q/beta t) t := by
  let S := {ω | speed*t+1*beta t ≤ score0 0 0 ω}
  let z := 2*q/beta t
  have hz : 0 < z := div_pos (by positivity) (beta_pos t)
  have hs : MeasurableSet S := measurableSet_le measurable_const (measurable_score0 _ _)
  have h₁ : Integrable (fun ω => X ω-speed*t) (clocks t) := (h.integrable t).sub (integrable_const (speed*(t:ℝ)))
  have h₂ := (integrable_const (μ := clocks t) (q^2)).indicator hs
  have h₃ : (∫ ω, 1+z*(X ω-speed*t)+S.indicator (fun _ => q^2) ω ∂clocks t) ≤
      centeredMGF z t := by
    apply integral_mono_ae (((integrable_const _).add (h₁.const_mul z)).add h₂)
      (seed_centered_integrable hz.le t)
    filter_upwards [h.range t] with ω hr
    simp only [Pi.add_apply]
    apply le_trans _ (exp_monotone (mul_le_mul_of_nonneg_left
      (sub_le_sub hr.2 (le_refl (speed*(t:ℝ)))) hz.le))
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw]
      apply quadratic hq
      have hh : speed*t+1*beta t ≤ X ω := le_trans hw hr.1
      exact le_trans (by rw [show z*beta t = 2*q from div_mul_cancel₀ _ (beta_pos t).ne'])
        (mul_le_mul_of_nonneg_left (by linarith only [hh] : beta t ≤ X ω-speed*t) hz.le)
    rw [Set.indicator_of_notMem hw,add_zero,add_comm]
    exact add_one_le_exp _
  rw [integral_add (f := fun ω => 1+z*(X ω-speed*t)) ((integrable_const _).add (h₁.const_mul z)) h₂,
    integral_add (integrable_const _) (h₁.const_mul z),integral_const_mul,
    integral_sub (h.integrable t) (integrable_const _),integral_indicator_const _ hs,
    smul_eq_mul,integral_const,integral_const,probReal_univ,one_smul,one_smul] at h₃
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (sq_nonneg _))).trans h₃

theorem mean_lower (hu : Response.BetaUpperGrowth) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ X : Slice → ℝ, ScoreRange X →
      c * beta t ≤ speed*t - ∫ ω, X ω ∂clocks t := by
  obtain ⟨p,hp,h⟩ := saving zero_lt_one
  obtain ⟨q,hq,hs⟩ := hu.small_tilt (half_pos hp)
  refine ⟨p*q/4,by positivity,fun t ht X hX => ?_⟩
  have hm := (lower_mgf hX hq (h t ht)).trans (hs t ht)
  have hb := beta_pos t
  rw [div_mul_eq_mul_div] at hm
  have h₀ : p*q^2/2 ≤ 2*q*(speed*t-(∫ ω, X ω ∂clocks t))/beta t := by
    rw [← neg_sub ((∫ ω, X ω ∂clocks t)),mul_neg,neg_div]
    linarith only [hm]
  rw [le_div_iff₀ hb] at h₀
  apply le_of_mul_le_mul_left _ hq
  linarith only [h₀]

end
end KPZ.HeightMoments
