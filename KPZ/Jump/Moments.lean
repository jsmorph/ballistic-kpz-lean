module

public import KPZ.Jump.FiniteDifference
public import KPZ.Jump.Scale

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

variable {P Q₀ : FieldLaw} {U₀ : Line → ℝ}

def mixed (σ : LineLaw) (ν : FieldLaw) (τ : Time) (a b c : ℝ) (k : ℕ) (U : Line → ℝ) :=
  ∫ w, bridge τ a b w ^ k * U (observable τ b c w) ∂(σ.prod ν : Measure Pair)

theorem Uniform.moments (h : Uniform σ P τ d δ K) (h' : Uniform σ Q₀ τ d δ L)
    (hd : δ ≤ 1) (hab : b-a = d) (hbc : b ≤ c) (hM : 1 ≤ M)
    (hmc : c ≤ b+M*canonicalWidth τ) (hl : 0 < l) (hk : k*l ≤ 1/4)
    (hU : Test 1 U₀) :
    |mixed σ P τ a b c k U₀ - mixed σ Q₀ τ a b c k U₀| ≤
      2*approxCost k*l*(2*expCost) +
        (2/l)^k * ((mgfCost K + mgfCost L)*(M+1)*√δ) := by
  have h₁ : a < b := sub_pos.mp (hab.symm ▸ h.length)
  have hi := exponential h.normal.brownian P h₁ (hab.le.trans h.short) τ
  have hj := exponential h.normal.brownian Q₀ h₁ (hab.le.trans h.short) τ
  refine hi.compare hj (hU.comp (measurable_observable _ _ _))
    (hU.comp (measurable_observable _ _ _)) hl hk ?_
  intro t ht ht'
  have hv : |t| ≤ 1/2 := by rwa [abs_of_nonneg ht]
  have h₂ := h.mgf hd hab hbc hM hmc hv hU
  have h₃ := h'.mgf hd hab hbc hM hmc hv hU
  rw [abs_sub_comm] at h₃
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))

private theorem arithmetic {L N : ℕ}  (hB : 0 ≤ B) (ht : 1 ≤ t)
    (h₁ : C+2^k*(B*2) ≤ t) :
    C*(1/t^(N+1)) +
      (2/(1/t^(N+1)))^k * (B*(t^L+1)*√(1/t^(2*((N+1)*k+L+(N+1))))) ≤ 1/t^N := by
  have hh := zero_lt_one.trans_le ht
  rw [mul_comm 2 ((N+1)*k+L+(N+1)),pow_mul,sqrt_div (by positivity),sqrt_one,
    sqrt_sq (by positivity)]
  have h₂ : t^L+1 ≤ 2*t^L := by linarith [one_le_pow₀ ht (n := L)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hB) (by positivity)) (by positivity))) ?_
  rw [pow_add t _ (N+1),pow_add t _ L,pow_mul t (N+1) k,pow_succ t N]
  field_simp
  rw [mul_pow _ 2 k]
  linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (t^N*t)^k by positivity)]

/-- Every fixed mixed moment of the clipped bridge and a bounded observation
of the output to its right agrees to all powers as the cut shrinks. -/
theorem gap_moments (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀) (L N k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ a b c : ℝ,
      b-a = short t → b ≤ c → c-b ≤ t^L →
      ∀ U : Line → ℝ, Test 1 U →
        |mixed σ P τ a b c k U - mixed σ Q₀ τ a b c k U| ≤ 1/t^N := by
  obtain ⟨K,hK,hi⟩ := at_scale h hs
  obtain ⟨H,hH,hj⟩ := at_scale h' hs'
  let j := 2*((N+1)*k+(L+20)+(N+1))
  let C := 2*approxCost k*(2*expCost)
  let B := mgfCost K+mgfCost H
  have hb : 0 ≤ B := (add_pos (mgfCost_pos hK) (mgfCost_pos hH)).le
  filter_upwards [hi j,hj j,eventually_ge_atTop 1,eventually_ge_atTop (4*(k:ℝ)),
    eventually_ge_atTop (C+2^k*(B*2))] with t hp hq ht ht' ht'' τ hτ a b c ha hbc hcb U hU
  have hm : c ≤ b+t^(L+20)*canonicalWidth τ := by
    rw [hτ.width (zero_lt_one.trans_le ht),pow_add,mul_assoc,mul_one_div,
      div_self (by positivity),mul_one]
    linarith
  have hk : k*(1/t^(N+1)) ≤ 1/4 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact ht'.trans (le_self_pow₀ ht (Nat.succ_ne_zero _))
  have he := (hp _ hτ).moments (hq _ hτ)
    ((one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ ht)).trans (by norm_num))
    ha hbc (one_le_pow₀ ht) hm (by positivity) hk hU
  rw [mul_right_comm (2*approxCost k)] at he
  exact he.trans (arithmetic hb ht ht'')

end
end KPZ.Jump
