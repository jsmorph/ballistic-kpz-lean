module

public import KPZ.Delay.Area

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Real

variable {M R H T : ℕ} {d : ℤ}

def failureBound (T H : ℕ) := (T:ℝ) * ((2*(10*T:ℕ)+1:ℝ) * (2*exp (-exp (-2)*H)))

theorem account (hd : 0 < d) (hr : d ∈ window 0 R)
    (h₁ : d.natAbs + 10*T ≤ M) (h₂ : 10*T + H + 1 ≤ M) :
    1 - (clocks T).real {ω | ¬ CommonEnd R ω} - 2*exp (-(T:ℝ)) ≤
      failureBound T H + 4*cost (limit H) * ∑ z ∈ window 0 (10*T), increment M T d (half z) := by
  apply (terminal_lower hr h₁).trans
  apply (terminal_le hd (show 10*T + H ≤ M by omega) T (limit H)).trans
  refine add_le_add (mul_le_mul_of_nonneg_left (trouble_bound h₂) (by positivity)) ?_
  rw [show 4*cost (limit H) = 2*cost (limit H)*2 by ring,mul_assoc (2*cost (limit H)) 2]
  apply mul_le_mul_of_nonneg_left _ (by have := cost_pos (limit H); positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => pay_upper hd (half_ordinary z) T M

theorem finite (hd : 0 < d) (hr : d ∈ window 0 R) (T H : ℕ) :
    1 - (clocks T).real {ω | ¬ CommonEnd R ω} - 2*exp (-(T:ℝ)) ≤
      failureBound T H + 2*cost (limit H) * flatStep T (flatLevel 0) d := by
  have ht := ((charge_limit d T (10*T)).const_mul (4*cost (limit H))).const_add (failureBound T H)
  apply le_trans _ (show failureBound T H + 4*cost (limit H) *
      (∑ z ∈ window 0 (10*T), (Experiment.pair 0 d).priceChange T (half z)) ≤ _ from ?_)
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (d.natAbs+10*T),eventually_ge_atTop (10*T+H+1)]
      with M h₁ h₂
    exact account hd hr h₁ h₂
  have h := mul_le_mul_of_nonneg_left (prices_le hd T (10*T))
    (show 0 ≤ 4*cost (limit H) from by have := cost_pos (limit H); positivity)
  linarith

end
end KPZ.Delay
