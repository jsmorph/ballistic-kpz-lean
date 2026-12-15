module

public import KPZ.Jump.Average.Estimates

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

namespace Average

open Fixed

def loss (θ : Params) (u a : ℝ) :=
  48*error u + sensitivity θ*fluct u^2*(θ.m*(a*(1/u^68)+θ.n*error u))

def coefficient (θ : Params) := 200 + 2*θ.m*(θ.n+1)*sensitivity θ + 4*(θ.m+θ.n)

theorem coefficient_pos (θ : Params) : 0 < coefficient θ := by
  have hs := sensitivity_nonneg θ
  unfold coefficient
  positivity

theorem error_pos (hu : 0 < u) : 0 < error u := by unfold error;positivity

theorem movement_cost (θ : Params) (hu : 1 ≤ u) (ha : 0 ≤ a) :
    36*error u + 2*loss θ u a ≤ coefficient θ*(error u + a*(1/u^138)) := by
  have hp := zero_lt_one.trans_le hu
  have hs := sensitivity_nonneg θ
  have he := error_pos hp
  have hv : fluct u^2 ≤ 1 :=
    pow_le_one₀ (fluct_pos hp).le ((one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ hu)).trans (by norm_num))
  have hi := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2*θ.m*θ.n*sensitivity θ*error u by positivity)
  have hj : fluct u^2*(1/u^68) = 1/u^138 := by unfold fluct;ring
  calc
    _ = 132*error u + 2*θ.m*θ.n*sensitivity θ*error u*fluct u^2 +
        2*θ.m*sensitivity θ*a*(fluct u^2*(1/u^68)) := by unfold loss;ring
    _ ≤ 132*error u + 2*θ.m*θ.n*sensitivity θ*error u*1 +
        2*θ.m*sensitivity θ*a*(1/u^138) := by rw [hj];gcongr
    _ ≤ _ := by
      unfold coefficient
      linarith only [he,
        show 0 ≤ (4*(θ.m+θ.n) + 2*θ.m*sensitivity θ)*error u by positivity,
        show 0 ≤ (200+4*(θ.m+θ.n)+2*θ.m*θ.n*sensitivity θ)*a*(1/u^138) by positivity]

theorem endpoint_cost (θ : Params) (hu : 1 ≤ u) :
    2*(θ.m*error u+θ.n*error u) + 4*error u + 2*error u + 2*(θ.m*error u+θ.n*error u) ≤
      coefficient θ*(1/u^134) := by
  have hp := zero_lt_one.trans_le hu
  have hs := sensitivity_nonneg θ
  have he := error_pos hp
  have hi : error u ≤ 1/u^134 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by decide : 134 ≤ 240))
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (coefficient_pos θ).le)
  unfold coefficient
  linarith only [he,show 0 ≤ (θ.m:ℝ)*(θ.n+1)*sensitivity θ*error u by positivity]

theorem sum_cost (θ : Params) (hu : 1 ≤ u) (hn : (n:ℝ) ≤ u^74)
    {f : ℕ → ℝ} (hf : ∑ i ∈ Finset.range n, f i ≤ θ.n*u^4) :
    (∑ i ∈ Finset.range n, coefficient θ*(error u + f i*(1/u^138))) ≤
      (θ.n+1) * coefficient θ * (1/u^134) := by
  have hp := zero_lt_one.trans_le hu
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  have hi : u^74*error u ≤ 1/u^134 := by
    rw [error,show u^74*(1/u^240) = 1/u^166 by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by decide))
  have hj : θ.n*u^4*(1/u^138) = θ.n*(1/u^134) := by field_simp
  have ha := (mul_le_mul_of_nonneg_right hn (error_pos hp).le).trans hi
  have hb := (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 1/u^138)).trans_eq hj
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (coefficient_pos θ).le).trans_eq (by ring)

end Average

end
end KPZ.Jump
