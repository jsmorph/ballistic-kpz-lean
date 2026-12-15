module

public import KPZ.Jump.Gap.Expansion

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

variable {P Q₀ : FieldLaw}

theorem absorb (C : ℝ) (N : ℕ) :
    ∀ᶠ t : ℝ in atTop, C*(1/t^(N+1)) ≤ 1/t^N := by
  filter_upwards [eventually_ge_atTop C,eventually_gt_atTop 0] with t ht ht'
  rw [pow_succ]
  field_simp
  exact ht

theorem Test.unit {Ω : Type*} [MeasurableSpace Ω] {φ : Ω → ℝ} (hφ : Test B φ)
    (hB : 0 < B) : Test 1 (fun x => φ x / B) := by
  refine ⟨hφ.measurable.div_const _,fun x => ?_⟩
  rw [abs_div,abs_of_pos hB,div_le_iff₀ hB,one_mul]
  exact hφ.bound _

private theorem scaled_term {N : ℕ} (ht : 2 ≤ t) (hB : 0 < B)
    (h : |x/B-y/B| ≤ 1/t^(N+9*k)) :
    |x/spread t^k-y/spread t^k| ≤ B*(1/t^N) := by
  have ht' : 0 < t := by linarith
  have hw := spread_pos ht
  rw [← sub_div,abs_div,abs_of_pos hB,div_le_iff₀ hB] at h
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < spread t^k),div_le_iff₀ (by positivity)]
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (spread_lower ht) k) (by positivity)))
  rw [pow_add,pow_mul]
  exact le_of_eq (by ring)

def MatchMoment (σ : LineLaw) (P Q : FieldLaw) (L N k : ℕ) (t : ℝ) : Prop :=
  ∀ τ : Time, AtScale t τ → ∀ a b c : ℝ, b-a = short t → b ≤ c → c-b ≤ t^L →
    ∀ U : Line → ℝ, Test gaussianCost U →
      |mixed σ P τ a b c k U / spread t^k - mixed σ Q τ a b c k U / spread t^k| ≤
        gaussianCost*(1/t^N)

theorem moment_rate (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀) (L N k : ℕ) :
    ∀ᶠ t : ℝ in atTop, MatchMoment σ P Q₀ L N k t := by
  filter_upwards [gap_moments h h' hs hs' L (N+9*k) k,eventually_ge_atTop (2:ℝ)]
    with t hm ht τ hτ a b c ha hb hc U hU
  apply scaled_term ht gaussianCost_pos
  have he := hm τ hτ a b c ha hb hc _ (hU.unit gaussianCost_pos)
  simpa only [mixed,mul_div_assoc',integral_div] using he

theorem polynomial_rate (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀) (L N k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ a b c : ℝ,
      b-a = short t → b ≤ c → c-b ≤ t^L → ∀ ψ : Observation → ℝ, Test 1 ψ →
      |gapPolynomial σ P τ t a b c k ψ - gapPolynomial σ Q₀ τ t a b c k ψ| ≤ 1/t^N := by
  have hm : ∀ᶠ t : ℝ in atTop, ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
      MatchMoment σ P Q₀ L (N+1) (i+2*j) t := by
    rw [Finset.eventually_all]
    intro i _
    exact (Finset.eventually_all _).mpr fun j _ => moment_rate h h' hs hs' _ _ _
  filter_upwards [hm,absorb ((k:ℝ)*k*gaussianCost) N] with t hm' ht τ hτ a b c ha hb hc ψ hψ
  rw [gapPolynomial,gapPolynomial,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht)
  have he : (k:ℝ)*k*gaussianCost*(1/t^(N+1)) =
      ∑ _i ∈ Finset.range k, ∑ _j ∈ Finset.range k, gaussianCost*(1/t^(N+1)) := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [he]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  exact hm' i hi j hj τ hτ a b c ha hb hc _ (hψ.coefficient _ _ _)

theorem smoothed_rate (h : Normalized σ P) (h' : Normalized σ Q₀)
    (hs : Spatial.OutputBound σ P) (hs' : Spatial.OutputBound σ Q₀) (L N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ τ : Time, AtScale t τ → ∀ a b c : ℝ,
      b-a = short t → b ≤ c → c-b ≤ t^L → ∀ ψ : Observation → ℝ, Test 1 ψ →
      |smoothed σ P τ t a b c ψ - smoothed σ Q₀ τ t a b c ψ| ≤ 1/t^N := by
  filter_upwards [expansion_rate h (N+1),expansion_rate h' (N+1),
    polynomial_rate h h' hs hs' L (N+1) (2*(N+1+1)),absorb 3 N]
    with t h₁ h₂ hm ht τ hτ a b c ha hb hc ψ hψ
  have h₃ := h₂ τ hτ a b c ha ψ hψ
  rw [abs_sub_comm] at h₃
  exact (abs_sub_le _ _ _).trans ((add_le_add (h₁ τ hτ a b c ha ψ hψ)
    ((abs_sub_le _ _ _).trans (add_le_add (hm τ hτ a b c ha hb hc ψ hψ) h₃))).trans
    (by linarith only [ht]))

end
end KPZ.Jump
