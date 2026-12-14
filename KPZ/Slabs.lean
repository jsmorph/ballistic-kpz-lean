module

public import KPZ.PoissonWords

@[expose] public section

namespace KPZ

open MeasureTheory Real
open scoped ENNReal NNReal
noncomputable section

theorem weight_add (N : ℕ) (s t : ℝ≥0) (n : ℕ) :
    weight N (s+t) n =
      ∑ k ∈ Finset.range (n+1), weight N s k * weight N t (n-k) := by
  simp only [weight, NNReal.coe_add]
  have hp (k : ℕ) : 0 ≤ exp (-(N : ℝ) * s) * (s : ℝ) ^ k / k.factorial := by positivity
  simp_rw [← ENNReal.ofReal_mul (hp _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  rw [mul_add, exp_add, add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  field_simp

theorem integral_append (B : Box) (s t : ℝ≥0) (f : History → ℝ≥0∞) :
    ∫⁻ r, ∫⁻ u, f (r ++ u) ∂historyLaw B t ∂historyLaw B s =
      ∫⁻ r, f r ∂historyLaw B (s+t) := by
  simp_rw [history_integral B t]
  rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
  simp_rw [lintegral_const_mul _ Measurable.of_discrete, history_integral B s,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm, double_sum, history_integral]
  refine tsum_congr fun n => ?_
  rw [weight_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← words_sum_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  ac_rfl

theorem append_historyLaw (B : Box) (s t : ℝ≥0) :
    MeasurePreserving (fun p : History × History => p.1 ++ p.2)
      ((historyLaw B s).prod (historyLaw B t)) (historyLaw B (s+t)) := by
  refine ⟨.of_discrete, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf .of_discrete,lintegral_prod _ Measurable.of_discrete.aemeasurable]
  exact integral_append B s t f

end
end KPZ
