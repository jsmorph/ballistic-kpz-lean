module

public import KPZ.Compression.Likelihood

@[expose] public section

namespace KPZ.Compression

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

variable {ι : Type*} [Fintype ι]

abbrev intervals (D : ι → Box) (t : ℝ≥0) :=
  law D (fun _ => t)

theorem unit_comparison (D : ι → Box) {τ : ℝ≥0} (hτ : 0 < τ) (A : Set (ι → History)) :
    (intervals D 1).real A ^ 2 ≤
      exp ((∑ i, ((D i).card : ℝ)) * (1 - (τ : ℝ))^2 / τ) * (intervals D τ).real A := by
  simpa only [cost, NNReal.coe_one, Finset.sum_mul, Finset.sum_div]
    using comparison D (fun _ => 1) (t := fun _ => τ) (fun _ => hτ) A

variable {n : ℕ} {D : Fin n → Box} {s C γ : ℝ} {τ : ℝ≥0}

theorem cubic_cost (hs : 0 < s) (hn : s^3 ≤ n) (hC : 0 ≤ C)
    (hD : ∀ i, ((D i).card : ℝ) ≤ C * s)
    (hτ : 1/2 ≤ (τ : ℝ)) (ht : (τ : ℝ) = 1 - γ*s/n) :
    (∑ i, ((D i).card : ℝ)) * (1 - (τ : ℝ))^2 / τ ≤ 2*C*γ^2 := by
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have ht' : 0 < (τ : ℝ) := lt_of_lt_of_le (by norm_num) hτ
  have hd : (∑ i, ((D i).card : ℝ)) ≤ n * (C*s) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
  calc
    _ ≤ n * (C*s) * (γ*s/n)^2 / τ := by
      rw [show 1 - (τ : ℝ) = γ*s/n by rw [ht, sub_sub_cancel]]
      gcongr
    _ = C * γ^2 * (s^3 / n) / τ := by field_simp
    _ ≤ C * γ^2 * 1 / (1/2) := by
      have : s^3 / n ≤ 1 := (div_le_one hn').mpr hn
      gcongr
    _ = _ := by ring

theorem cubic_comparison (hs : 0 < s) (hn : s^3 ≤ n) (hC : 0 ≤ C)
    (hD : ∀ i, ((D i).card : ℝ) ≤ C * s)
    (hτ : 1/2 ≤ (τ : ℝ)) (ht : (τ : ℝ) = 1 - γ*s/n) (A : Set (Fin n → History)) :
    (intervals D 1).real A ^ 2 ≤ exp (2*C*γ^2) * (intervals D τ).real A := by
  have hτ' : 0 < τ := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hτ)
  exact (unit_comparison D hτ' A).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (cubic_cost hs hn hC hD hτ ht)) measureReal_nonneg)

end
end KPZ.Compression
