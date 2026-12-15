module

public import KPZ.OnePoint
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import KPZ.Calibration.WeakMoments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real Asymptotics
open scoped NNReal
noncomputable section

variable {u : ℝ≥0 → ℝ} {a p : ℝ} {ν : ProbabilityMeasure ℝ}

theorem FlatLimit.mean_littleO (h : FlatLimit cubeScale a ν) :
    (fun t : ℝ≥0 => mean t - (speed*t + a*moment ν 1*cubeScale t)) =o[atTop] cubeScale := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop 0] with t ht he
    exact ((cubeScale_pos ht).ne' he).elim
  have h₁ := h.mean_expansion.sub_const (a*moment ν 1)
  rw [sub_self] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← sub_sub,sub_div (mean t - speed*t),mul_div_cancel_right₀ _ (cubeScale_pos ht).ne']

theorem FlatLimit.variance_equivalent (h : FlatLimit cubeScale a ν)
    (ha : 0 < a) (hv : 0 < lawVariance ν) :
    heightVariance ~[atTop] (fun t => a^2*lawVariance ν*(t:ℝ)^(2/3:ℝ)) := by
  have h₁ := h.variance_expansion.div_const (a^2*lawVariance ν)
  rw [div_self (by positivity)] at h₁
  apply isEquivalent_of_tendsto_one
  refine h₁.congr fun t => ?_
  rw [Pi.div_apply,div_div,cubeScale_sq,mul_comm]

private theorem abs_rpow_bound {k : ℕ} (hp : 0 ≤ p) (hk : p ≤ k) (x : ℝ) :
    |x|^p ≤ 1 + x^(k*2) := by
  rcases le_total |x| 1 with hx|hx
  · exact (rpow_le_one (abs_nonneg _) hx hp).trans (le_add_of_nonneg_right
      (by rw [pow_mul]; exact sq_nonneg _))
  have h : p ≤ ((k*2:ℕ):ℝ) := hk.trans (by exact_mod_cast (show k ≤ k*2 by omega))
  refine (rpow_le_rpow_of_exponent_le hx h).trans ?_
  rw [rpow_natCast,← abs_pow,pow_mul,abs_of_nonneg (sq_nonneg _)]
  exact le_add_of_nonneg_left zero_le_one

private theorem integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hi : ∀ k : ℕ, Integrable (fun ω => f ω ^ k) μ) (hp : 0 ≤ p) :
    Integrable (fun ω => |f ω|^p) μ := by
  obtain ⟨k,hk⟩ := exists_nat_ge p
  apply ((integrable_const (1:ℝ)).add (hi (k*2))).mono' (by fun_prop)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  exact abs_rpow_bound hp hk _

theorem fluctuation_absolute_integrable (u : ℝ≥0 → ℝ) (t : ℝ≥0) (hp : 0 ≤ p) :
    Integrable (fun ω => |fluctuation u t ω|^p) (clocks t) :=
  integrable_abs_rpow (measurable_fluctuation _ _) (fluctuation_integrable _ _) hp

theorem FlatLimit.absolute_finite (h : FlatLimit u a ν) (hp : 0 ≤ p) :
    Integrable (fun x => |x|^p) (ν : Measure ℝ) :=
  integrable_abs_rpow measurable_id h.finite hp

theorem FlatLimit.absolute_moments (h : FlatLimit u a ν) (ha : 0 < a) (hp : 0 ≤ p) :
    Tendsto (fun t => ∫ ω, |fluctuation u t ω|^p ∂clocks t) atTop
      (𝓝 (a^p * ∫ x, |x|^p ∂(ν : Measure ℝ))) := by
  have h₂ : 0 ≤ p*2 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (p*2)
  let C := a^(k*2)*moment ν (k*2) + 1
  have hb : ∀ᶠ t : ℝ≥0 in atTop,
      Integrable (fun ω => (|fluctuation u t ω|^p)^2) (clocks t) ∧
      (∫ ω, (|fluctuation u t ω|^p)^2 ∂clocks t) ≤ 1+C := by
    filter_upwards [(h.moments (k*2)).eventually_le_const (lt_add_one _)] with t ht
    have hi := fluctuation_absolute_integrable u t h₂
    simp_rw [← rpow_mul_natCast (abs_nonneg _),Nat.cast_ofNat]
    refine ⟨hi,(integral_mono hi ((integrable_const (1:ℝ)).add
      (fluctuation_integrable u t (k*2))) (fun ω => abs_rpow_bound h₂ hk _)).trans ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (fluctuation_integrable _ _ _),
      integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl ht
  have ht := h.distribution.continuous_comp (g := fun x => |x|^p)
    ((continuous_rpow_const hp).comp continuous_abs)
  have h₁ := weak_mean ht hb
  simpa only [Function.comp_apply,abs_mul,abs_of_pos ha,Real.mul_rpow ha.le (abs_nonneg _),
    integral_const_mul] using h₁

end
end KPZ
