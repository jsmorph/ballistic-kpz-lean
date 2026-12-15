module

public import KPZ.Mixing.Rates

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

theorem bounded_ratios {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {C q : ℝ} (hC : 0 < C) (hq : 0 < q) (hq' : q < 1)
    (h : ∀ᶠ k in atTop, f (k+1) ≤ f k * (1 + C*q^k)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, f k ≤ B := by
  let u := fun k : ℕ => C*q^k/(1-q)
  have hu (k) : 0 ≤ u k := div_nonneg (by positivity) (by linarith)
  have he (k) : C*q^k + u (k+1) = u k := by
    unfold u
    rw [pow_succ]
    field_simp
    ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hm {k : ℕ} (hk : N ≤ k) :
      f (k+1) * exp (u (k+1)) ≤ f k * exp (u k) := by
    apply (mul_le_mul_of_nonneg_right (hN _ hk) (exp_pos _).le).trans
    rw [mul_assoc, ← he k, exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((add_comm _ _).trans_le (Real.add_one_le_exp _)) (exp_pos _).le) (hf k)
  have hb (k) (hk : N ≤ k) : f k * exp (u k) ≤ f N * exp (u N) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hm hk).trans ih
  refine ⟨f N * exp (u N) + 1,add_pos_of_nonneg_of_pos
    (mul_nonneg (hf N) (exp_pos _).le) zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (le_mul_of_one_le_right (hf k) (one_le_exp_iff.mpr (hu k))).trans
    ((hb k hk).trans (le_add_of_nonneg_right zero_le_one))

theorem dyadic_bound {V : ℕ → ℝ} (hv : ∀ m, 0 ≤ V m)
    {E δ : ℝ} (hE : 0 < E) (hδ : 0 < δ)
    (h : ∀ᶠ m in atTop, V (m+m) ≤ 2*V m + E*((m:ℝ)+V m)/(m:ℝ)^δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in atTop, V (2^k) ≤ B*(2:ℝ)^k := by
  let f := fun k : ℕ => 1 + V (2^k)/(2:ℝ)^k
  have hf (k) : 0 ≤ f k := add_nonneg zero_le_one (div_nonneg (hv _) (by positivity))
  have hq : (2:ℝ)^(-δ) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : ∀ᶠ k in atTop, f (k+1) ≤ f k * (1 + E/2*((2:ℝ)^(-δ))^k) := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℕ) < 2)).eventually h] with k hk
    rw [Nat.cast_pow,Nat.cast_ofNat] at hk
    have he : ((2:ℝ)^(-δ))^k = (((2:ℝ)^k)^δ)⁻¹ := by
      rw [← rpow_mul_natCast (by norm_num),← rpow_natCast_mul (by norm_num),
        ← rpow_neg (by positivity)]
      congr 1
      ring
    unfold f
    rw [he,show (2:ℕ)^(k+1) = 2^k+2^k by ring,pow_succ]
    calc
      _ ≤ 1 + (2*V (2^k) + E*((2:ℝ)^k+V (2^k))/((2:ℝ)^k)^δ) / ((2:ℝ)^k*2) := by gcongr
      _ = _ := by field_simp; ring
  obtain ⟨B,hB,h⟩ := bounded_ratios hf (half_pos hE) (by positivity) hq hs
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with k hk
  exact (div_le_iff₀ (by positivity)).mp
    ((le_add_of_nonneg_left zero_le_one).trans hk)

end
end KPZ.Brownian
