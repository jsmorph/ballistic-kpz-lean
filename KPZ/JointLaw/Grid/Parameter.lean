module

public import KPZ.JointLaw.Grid.Assembly

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

variable {k : ℕ} {M : ℝ}

theorem choices (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u : ℝ in atTop,
      exp (-u) ≤ 1/((u^m)^3 * u^10) ∧
      ∃ n : ℕ, u^k * u^5 * 2^n ≤ u^m ∧
        exp (-Right.rate * n / 2) ≤ 1/((u^k)^3 * u^25) ∧
        exp (-6*n) ≤ 1/((u^m)^3 * u^10) := by
  have hδ := Right.rate_pos
  have h₁ : Tendsto (fun m : ℕ => Right.rate * m / 3) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).atTop_div_const (by norm_num)
  filter_upwards [h₁.eventually (eventually_ge_atTop (3*(k:ℝ)+25)),
    eventually_ge_atTop (3*(k+6))] with m hm hm'
  have h₂ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (m*3+10)).eventually_lt_const zero_lt_one
  filter_upwards [h₂,eventually_ge_atTop (3:ℝ)] with u he hu
  have hu' : 0 < u := by linarith
  have hlog : 1 ≤ log u := (Real.le_log_iff_exp_le hu').mpr (by linarith [Real.exp_one_lt_d9])
  have h₀ : 0 ≤ log u := by linarith
  have hm'' : 3*((k:ℝ)+6) ≤ m := by exact_mod_cast hm'
  let n := ⌈2*(m:ℝ)/3 * log u⌉₊
  have h₃ : 2*(m:ℝ)/3 * log u ≤ n := Nat.le_ceil _
  have h₄ : (n:ℝ) < 2*(m:ℝ)/3 * log u + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, n, ?_, ?_, ?_⟩
  · rw [← pow_mul,← pow_add,mul_comm]
    exact he.le
  · apply le_trans _ (Real.exp_log (by positivity : 0 < u^m)).le
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
    have hl : log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
    push_cast
    linarith only [h₄,hlog,mul_le_mul_of_nonneg_right hm'' h₀,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [one_div,← Real.exp_log (by positivity : 0 < (u^k)^3 * u^25),
      ← Real.exp_neg,Real.exp_le_exp,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hm h₀,mul_le_mul_of_nonneg_left h₃ hδ.le]
  rw [one_div,← Real.exp_log (by positivity : 0 < (u^m)^3 * u^10),
    ← Real.exp_neg,Real.exp_le_exp,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  have hm₀ : (10:ℝ) ≤ m := by linarith
  linarith only [mul_le_mul_of_nonneg_right hm₀ h₀,h₃]

theorem feasible (hu : 100 ≤ u) (hD : 1 ≤ D) (hn : D * u^5 * 2^n ≤ M) :
    Works u (1/M) D (u^4/M) ((1/(D*u))^2) n := by
  have hu' : 1 ≤ u := by linarith
  have hM : D * u^5 ≤ M :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hn
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hm' : u^5 ≤ M := (le_mul_of_one_le_left (by positivity) hD).trans hM
  have h₁ : 100*u ≤ M := calc
    _ ≤ u^2 := by nlinarith
    _ ≤ _ := (pow_le_pow_right₀ hu' (by norm_num : 2 ≤ 5)).trans hm'
  have hs : 40*u*(1/M)^2 ≤ 1/2 := by
    field_simp
    nlinarith [sq_nonneg (M-1)]
  have h₂ : 0 < D*u := by positivity
  have h₃ : 100 ≤ D*u := hu.trans (le_mul_of_one_le_left (by positivity) hD)
  refine ⟨hu',by positivity,hs,by positivity,?_,by positivity,?_,by positivity,?_,?_⟩
  · field_simp
    nlinarith [sq_nonneg (D*u-1)]
  · rw [Real.sqrt_sq (by positivity)]
    field_simp
    exact le_rfl
  · have he : √(40*u*(1/M)^2) ≤ u/M := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      field_simp
      nlinarith
    have h₄ : D ≤ M := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu')).trans hM
    have h₅ : D*(40*u*(1/M)^2) ≤ 40*u/M := by field_simp;linarith
    have h₆ : u*(1/M)+2*(2*(u/M*u))+40*u/M ≤ u^4/M := by
      field_simp
      nlinarith [pow_le_pow_right₀ hu' (by norm_num : 3 ≤ 4),
        mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
    exact le_trans (add_le_add (add_le_add_right (by gcongr) _) h₅) h₆
  · have hl : Right.scale (u^4/M) 2 n ≤ 1/(D*u) := by
      rw [Right.scale]
      field_simp
      linarith only [hn]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (by
      unfold Right.scale; positivity) hl _)

end
end KPZ.JointLaw.Branch
