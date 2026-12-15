module

public import KPZ.Baseline.Norm

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance Response

variable {a b : ℝ}

theorem center {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {z p A : ℝ} (hX : Integrable X μ)
    (h : NormBound μ (fun ω => X ω-z) (ENNReal.ofReal p) A) (hp : 1 ≤ p) :
    NormBound μ (fun ω => X ω - ∫ ξ, X ξ ∂μ) (ENNReal.ofReal p) (2*A) := by
  have hp' := ENNReal.one_le_ofReal.mpr hp
  have hm := h.mean hp'
  rw [integral_sub hX (integrable_const _),integral_const,probReal_univ,one_smul] at hm
  have hc : NormBound μ (fun _ => (∫ ξ, X ξ ∂μ)-z) (ENNReal.ofReal p) A := by
    refine ⟨memLp_const _,?_⟩
    rw [lpNorm_const (zero_lt_one.trans_le hp').ne' (NeZero.ne _),Real.norm_eq_abs,
      probReal_univ,Real.one_rpow,mul_one]
    exact hm
  rw [two_mul]
  apply (h.sub hc hp').congr
  exact Eventually.of_forall fun ω => by simp only [Pi.sub_apply];ring

/-- Centering at the first level with mean hitting time at least t gives linear
growth in the moment order, uniformly up to any derivative-separated speed. -/
theorem linear (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hd : deriv loss a < deriv loss b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ a*t →
      ∀ p : ℝ, 1 ≤ p →
        NormBound (clocks t) (fun ω => Q0 t 0 x ω - B t x) (ENNReal.ofReal p) (C*p*√(t:ℝ)) := by
  obtain ⟨A,hA,ht⟩ := tail ha hab hb hd
  refine ⟨2*constant*A,by have := constant_pos;positivity,?_⟩
  intro t ht' x hx p hp
  obtain ⟨k,hk⟩ := anchor t x
  have ht₀ : 0 < (t:ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le ht')
  let z := speed*t-k
  have hg := norm_tail (μ := clocks t) (f := fun ω => Q0 t 0 x ω - z)
    (by fun_prop) (show 0 < A*√(t:ℝ) by positivity) (fun u hu =>
      (ht t ht' x hx k hk u hu).imp fun ω hω => by
        rw [show Q0 t 0 x ω-z = (k:ℝ)-score0 0 x ω by unfold Q0 z;ring,abs_sub_comm,
          mul_right_comm]
        exact hω) hp
  exact (center (Q0_integrable _ _ _) hg hp).mono (by linarith only)

/-- Lemma 17.3. -/
theorem lemma_17_3 (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (hd : deriv loss a < deriv loss b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 1 ≤ t → ∀ x : ℤ, |(x:ℝ)| ≤ a*t →
      ∀ p : ℝ, 2 ≤ p →
        NormBound (clocks t) (fun ω => Q0 t 0 x ω - B t x) (ENNReal.ofReal p) (C*p^4*√(t:ℝ)) := by
  obtain ⟨C,hC,h⟩ := linear ha hab hb hd
  refine ⟨C,hC,?_⟩
  intro t ht x hx p hp
  have hp' : 1 ≤ p := by linarith
  exact (h t ht x hx p hp').mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hp' (by norm_num : (4:ℕ) ≠ 0)) hC.le) (sqrt_nonneg _))

end
end KPZ.Baseline
