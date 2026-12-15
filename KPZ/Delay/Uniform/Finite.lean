module

public import KPZ.Delay.Uniform.Residual

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

theorem step_nonneg (T : ℝ≥0) (hd : 0 < d) : 0 ≤ flatStep T (flatLevel 0) d := by
  have he : (Experiment.pair 0 d).Separated := by
    rw [Experiment.separated_iff]
    rintro i hi
    obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    exact hd
  have hh := Experiment.response_nonneg he T
  rw [Experiment.response_eq,Experiment.pair_left] at hh
  exact nonneg_of_mul_nonneg_left (by rw [← div_eq_mul_inv]; exact hh)
    (by norm_num : 0 < (2:ℝ)⁻¹)

private theorem allowance (hm : 8 ≤ m) :
    failureBound m (shells m) ≤ exp (-2)/4 := by
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  rw [failureBound]
  push_cast
  calc
    _ ≤ (m:ℝ) * (21*m * (2*(1/(m:ℝ)^8))) := by
      gcongr
      · linarith
      exact miss_rate hm
    _ = 42/(m:ℝ)^6 := by field_simp; norm_num
    _ ≤ 1/36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : 0 < (36:ℝ))]
      linarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (8:ℝ)) hm' 6]
    _ ≤ exp (-2)/4 := by
      have he : exp 2 ≤ 9 := by
        rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
        nlinarith [exp_one_lt_three,(exp_pos 1)]
      rw [exp_neg,← one_div]
      linarith [one_div_le_one_div_of_le (exp_pos 2) he]

private theorem ledger (T : ℝ≥0) (hd : 0 < d) (hM : cutoff T + H + 1 ≤ M)
    (hM' : d.natAbs ≤ M) :
    (historyLaw (window 0 M) T).real (Terminal d (cutoff T)) ≤
      failureBound ⌈(T:ℝ)⌉₊ H + (1-exp (-2)) +
        4 * cost (limit H) * ∑ z ∈ window 0 (cutoff T), Delay.increment M T d (half z) := by
  let m := ⌊(T:ℝ)⌋₊
  have ht : (m:ℝ≥0) ≤ T := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_natCast]; exact Nat.floor_le T.coe_nonneg)
  have hs : T - (m:ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_sub ht,NNReal.coe_one,NNReal.coe_natCast]
    linarith only [show (T:ℝ) < m+1 from Nat.lt_floor_add_one _])
  have hh := residual (U := cutoff T) (H := H) hd (by omega) hM' hs m (limit H)
  rw [tsub_add_cancel_of_le ht] at hh
  apply hh.trans
  apply add_le_add
  · apply add_le_add _ le_rfl
    exact mul_le_mul (Nat.cast_le.mpr (Nat.floor_le_ceil _)) (trouble_bound hM)
      measureReal_nonneg (by positivity)
  rw [show 4*cost (limit H) = 2*cost (limit H)*2 by ring,mul_assoc (2*cost (limit H)) 2]
  apply mul_le_mul_of_nonneg_left _ (by have := cost_pos (limit H); positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => pay_upper hd (half_ordinary z) T M

private theorem step (hT : 8 ≤ T) (hd : 0 < d)
    (hh : ∀ᶠ M : ℕ in atTop,
      1-exp (-2)/4 ≤ (historyLaw (window 0 M) T).real (Terminal d (cutoff T))) :
    exp (-2) / (4*constant) ≤ (log (2+(T:ℝ)))^2 * flatStep T (flatLevel 0) d := by
  let c := ⌈(T:ℝ)⌉₊
  let H := shells c
  have hc : 8 ≤ c := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (show ((8:ℕ):ℝ) ≤ T by exact_mod_cast hT).trans (Nat.le_ceil _)
  have ht := ((charge_limit d T (cutoff T)).const_mul (4*cost (limit H))).const_add
    (failureBound c H + (1-exp (-2)))
  have h := ge_of_tendsto ht (b := 1-exp (-2)/4) (by
    filter_upwards [hh,eventually_ge_atTop (cutoff T + H + 1),eventually_ge_atTop d.natAbs]
      with M h₁ h₂ h₃ using h₁.trans (ledger T hd h₂ h₃))
  have h₁ := mul_le_mul_of_nonneg_left (prices_le hd T (cutoff T))
    (show 0 ≤ 4*cost (limit H) by have := cost_pos (limit H); positivity)
  have ha : failureBound c H ≤ exp (-2)/4 := allowance hc
  have hc₁ : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hc₂ : (c:ℝ) ≤ 2+(T:ℝ) :=
    (Nat.ceil_lt_add_one T.coe_nonneg).le.trans (by linarith)
  have hC := constant_pos
  have h₂ : cost (limit H) ≤ constant * (log (2+(T:ℝ)))^2 :=
    (shell_cost hc).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg hc₁) (log_le_log (zero_lt_one.trans_le hc₁) hc₂) 2) hC.le)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,h₁,ha,mul_le_mul_of_nonneg_right h₂ (step_nonneg T hd)]

theorem finite :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧
      ∀ n T : ℝ≥0, K ≤ n → K*n ≤ (T:ℝ) → ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ spatialWidth n →
        c ≤ (log (2+(T:ℝ)))^2 * flatStep T (flatLevel 0) d := by
  obtain ⟨K,hK,h⟩ := terminal (show 0 < exp (-2)/4 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 8))
  let L := max K (N:ℝ)
  have hL := hK.trans (le_max_left K (N:ℝ))
  have hC := constant_pos
  refine ⟨_,L,by exact div_pos (exp_pos (-2)) (show 0 < 4*constant by positivity),hL,?_⟩
  intro n T hn hT d hd hw
  have h₁ : n ≤ T := NNReal.coe_le_coe.mp ((le_mul_of_one_le_left n.coe_nonneg hL).trans hT)
  have h₂ : N ≤ T := (NNReal.coe_le_coe.mp ((le_max_right _ _).trans hn)).trans h₁
  obtain ⟨h,h₃⟩ := hN T h₂
  exact step h₃ (by exact_mod_cast hd) (h n (by exact_mod_cast hL.trans hn)
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) n.coe_nonneg).trans hT) d hw)

end
end KPZ.Delay.Uniform
