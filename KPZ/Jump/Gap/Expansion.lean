module

public import KPZ.Jump.Gap.Smear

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

variable {ψ : Observation → ℝ}

def gapPolynomial (σ : LineLaw) (ν : FieldLaw) (τ : Time) (t a b c : ℝ) (k : ℕ)
    (ψ : Observation → ℝ) :=
  ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
    mixed σ ν τ a b c (i+2*j) (testCoefficient t i j ψ) / spread t ^ (i+2*j)

theorem expansion_bound (h : Normalized σ ν) (ht : 2 ≤ t)
    (ha : b-a = short t) (c : ℝ) (k : ℕ) (hψ : Test 1 ψ)
    (h₁ : NormBound (σ.prod ν : Measure Pair) (fun w => |bridge τ a b w / spread t|^k) 1 B)
    (h₂ : NormBound (σ.prod ν : Measure Pair) (fun w => |bridge τ a b w / spread t|^(3*k)) 1 C) :
    |smoothed σ ν τ t a b c ψ - gapPolynomial σ ν τ t a b c k ψ| ≤
      gaussianError k * (B+C) := by
  have ht' : 1 ≤ t := by linarith
  have hab := short_pos (zero_lt_one.trans_le ht')
  have he := exponential h.brownian ν (show a < b by linarith only [ha,hab])
    (ha.le.trans (short_le ht')) τ
  let U i j (w : Pair) := testCoefficient t i j ψ (observable τ b c w)
  let X (w : Pair) := bridge τ a b w / spread t
  have hi (i j : ℕ) : Integrable (fun w => X w^(i+2*j)*U i j w) (σ.prod ν : Measure Pair) := by
    have hu : Test gaussianCost (U i j) := (hψ.coefficient t i j).comp (measurable_observable _ _ _)
    have hm := (norm_weight (he.norm (i+2*j)) hu gaussianCost_pos.le).finite.integrable (by norm_num)
    simp only [X,div_pow,div_mul_eq_mul_div]
    exact hm.div_const _
  have hj (i : ℕ) := integrable_finsetSum (Finset.range k) (fun j _ => hi i j)
  have hv := integrable_finsetSum (Finset.range k) (fun i _ => hj i)
  have hm := ((hψ.smear t).comp ((measurable_bridge τ a b).prodMk
    (measurable_observable τ b c))).integrable (σ.prod ν : Measure Pair)
  have hx : gapPolynomial σ ν τ t a b c k ψ =
      ∫ w, (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        X w^(i+2*j)*U i j w) ∂(σ.prod ν : Measure Pair) := by
    rw [integral_finsetSum _ (fun i _ => hj i)]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
    simp only [gapPolynomial,mixed,U,X,div_pow,div_mul_eq_mul_div,integral_div]
  simp only [Function.comp_def] at hm
  rw [smoothed,hx,← integral_sub hm hv,← Real.norm_eq_abs]
  have hw := ((h₁.finite.integrable le_rfl).add (h₂.finite.integrable le_rfl)).const_mul
    (gaussianError k)
  refine (norm_integral_le_of_norm_le hw ?_).trans ?_
  · filter_upwards with w
    rw [Real.norm_eq_abs]
    exact hψ.expansion ht k _ _
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (h₁.finite.integrable le_rfl) (h₂.finite.integrable le_rfl)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((le_abs_self _).trans (h₁.mean le_rfl)) ((le_abs_self _).trans (h₂.mean le_rfl)))
    (gaussianError_pos _).le

private theorem power_error {N : ℕ} (ht : 1 ≤ t) (hC : 1 ≤ C)
    (hk : k = 2*(N+1)) (ht' : gaussianError k*(B^k+C^(3*k)) ≤ t) :
    gaussianError k * ((B/√t)^k + (C/√t)^(3*k)) ≤ 1/t^N := by
  have ht₁ := zero_lt_one.trans_le ht
  have h₁ : 1 ≤ √t := one_le_sqrt.mpr ht
  have h₂ : (C / √t)^(3*k) ≤ C^(3*k) / √t^k := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by have := zero_le_one.trans hC;positivity)
      (by positivity) (pow_le_pow_right₀ h₁ (by omega))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) (gaussianError_pos _).le)
  rw [div_pow,← add_div,mul_div_assoc',show √t^k = t^(N+1) by rw [hk,pow_mul,sq_sqrt ht₁.le],
    pow_succ]
  field_simp
  exact ht'

theorem expansion_rate (h : Normalized σ ν) (N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ a b c : ℝ, b-a = short t →
      ∀ ψ : Observation → ℝ, Test 1 ψ →
      |smoothed σ ν τ t a b c ψ - gapPolynomial σ ν τ t a b c (2*(N+1)) ψ| ≤ 1/t^N := by
  let k := 2*(N+1)
  have hk : 1 ≤ k := by unfold k;omega
  obtain ⟨B,_,h₁⟩ := scaled_power h k hk
  obtain ⟨C,hC,h₂⟩ := scaled_power h (3*k) (by omega)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (gaussianError k*(B^k+C^(3*k)))] with t ht ht' τ hτ a b c ha ψ hψ
  exact (expansion_bound h ht ha c k hψ (h₁ t ht τ hτ a b ha) (h₂ t ht τ hτ a b ha)).trans
    (power_error (by linarith) hC rfl ht')

end
end KPZ.Jump
