module

public import KPZ.Jump.Gap

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

variable {U₀ : Line → ℝ}

def centerCost (K : ℝ) := singleCost K * exp 1 + cost (exp 1) 2 * 2 + 2*densityCost

theorem centerCost_pos (hK : 1 ≤ K) : 0 < centerCost K := by
  have h₁ := singleCost_pos hK
  have h₂ := cost_pos (exp_pos 1) 2
  have h₃ := densityCost_pos
  unfold centerCost
  positivity

theorem Uniform.centered_gap (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (hab : b-a = d) (hbc : b ≤ c) (hM : 1 ≤ M) (hmc : c ≤ b+M*canonicalWidth τ)
    (hp : |p| ≤ 1) (hU : Test 1 U₀) :
    |exp (-phase τ p)*centered σ ν τ a b c p U₀ - pinnedMean σ b c U₀| ≤
      centerCost K * (M+1)*√δ := by
  have h₁ := h.left hd hab hp
  have h₂ := mul_le_mul h₁ (centered_bound σ ν τ a b c hp hU) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  rw [← abs_mul,sub_mul,abs_sub_comm] at h₂
  have ht := h.coupled_product hab hbc hM hmc hp hU
  rw [abs_sub_comm] at ht
  have hh := (abs_sub_le _ _ _).trans (add_le_add h₂ ht)
  have hi := (abs_sub_le _ _ _).trans (add_le_add hh (h.coupled_mean hab hbc hp hU))
  have h₃ := pow_le_of_le_one h.error.le hd (by decide : 2 ≠ 0)
  have h₄ := le_sqrt_of_sq_le h₃
  have h₅ := (h₃.trans h₄)
  have h₆ : √δ ≤ (M+1)*√δ := le_mul_of_one_le_left (sqrt_nonneg _) (by linarith)
  have hc := singleCost_pos h.factor
  have hk := cost_pos (exp_pos 1) 2
  have hg := densityCost_pos
  have hM' := zero_le_one.trans hM
  apply hi.trans
  unfold centerCost
  linarith only [mul_le_mul_of_nonneg_left h₆ (show 0 ≤ singleCost K*exp 1 by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ cost (exp 1) 2*2*(M+1) by positivity),
    mul_le_mul_of_nonneg_left (h₄.trans h₆) hg.le]

def momentTransform (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b c l : ℝ) (U : Line → ℝ) :=
  ∫ w, exp (l * bridge τ a b w) * U (observable τ b c w) ∂(σ.prod ν : Measure Pair)

theorem centered_eq (h : Brownian.Law σ 2) (ν : FieldLaw) (τ : Time)
    (hab : a < b) (c l : ℝ) (hU : Test 1 U₀) :
    momentTransform σ ν τ a b c l U₀ =
      exp (l^2*(b-a))*centered σ ν τ a b c (2*l) U₀ := by
  let G (w : Pair) := atom (2*l) 0 (gain τ 0 b w) * U₀ (observable τ b c w)
  have hm : Measurable G := ((continuous_atom _ _).measurable.comp
    (measurable_gain _ _ _)).mul (hU.measurable.comp (measurable_observable _ _ _))
  have hh := cameron_integral h (by norm_num) hab (2*l) ν hm
  simp only [G,gain_add] at hh
  rw [centered,hh,← integral_const_mul]
  unfold momentTransform
  apply integral_congr_ae
  filter_upwards with w
  simp only [bridge,atom,density,← mul_assoc,← exp_add]
  congr 2
  push_cast
  ring

def mgfCost (K : ℝ) := (exp 1 * exp 1) * centerCost K

theorem mgfCost_pos (hK : 1 ≤ K) : 0 < mgfCost K :=
  mul_pos (mul_pos (exp_pos _) (exp_pos _)) (centerCost_pos hK)

theorem Uniform.mgf (h : Uniform σ ν τ d δ K) (hd : δ ≤ 1)
    (hab : b-a = d) (hbc : b ≤ c) (hM : 1 ≤ M) (hmc : c ≤ b+M*canonicalWidth τ)
    (hl : |l| ≤ 1/2) (hU : Test 1 U₀) :
    |momentTransform σ ν τ a b c l U₀ -
      exp (l^2*d+phase τ (2*l))*pinnedMean σ b c U₀| ≤ mgfCost K * (M+1)*√δ := by
  have hp : |2*l| ≤ 1 := by rw [abs_mul];norm_num;linarith
  have he : exp (l^2*d) ≤ exp 1 := by
    have hl' : l^2 ≤ 1 := by
      simpa using sq_le_sq.mpr ((hl.trans (by norm_num : (1:ℝ)/2 ≤ 1)).trans (le_abs_self _))
    exact exp_le_exp.mpr ((mul_le_of_le_one_right (sq_nonneg _) h.short).trans hl')
  have hf : exp (l^2*d+phase τ (2*l)) ≤ exp 1*exp 1 := by
    rw [exp_add];exact mul_le_mul he (phase_exp h.time hp).1 (exp_pos _).le (exp_pos _).le
  have hi := h.centered_gap hd hab hbc hM hmc hp hU
  have hh := mul_le_mul hf hi (abs_nonneg _) (by positivity)
  rw [← abs_of_pos (exp_pos (l^2*d+phase τ (2*l))),← abs_mul,mul_sub,
    ← mul_assoc _ (exp _),← exp_add,add_neg_cancel_right] at hh
  rw [centered_eq h.normal.brownian ν τ (sub_pos.mp (hab.symm ▸ h.length)) c l hU,hab]
  exact hh.trans_eq (by unfold mgfCost; ring)

end
end KPZ.Jump
