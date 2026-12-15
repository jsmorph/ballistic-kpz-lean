module

public import KPZ.Response.NestDense

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

variable {m K b r : ℕ} {L : Fin m → Layer} {M τ : ℝ≥0∞}

theorem rate_finite (hM : M ≠ ⊤) (hτ : τ ≠ ⊤) : rate M τ ≠ ⊤ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hM hτ))

theorem rate_small (M : ℝ≥0∞) (b : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ (rate M (ENNReal.ofReal ε)).toReal ≤ exp (-((b:ℝ)+1)) := by
  have ht : Tendsto (fun t : ℝ => 2*(M.toReal*t)^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous fun t : ℝ => 2*(M.toReal*t)^(1/2:ℝ) from by fun_prop)
    simpa [ContinuousWithinAt,Real.zero_rpow] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  obtain ⟨ε,he,hε⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and (ht.eventually
    (gt_mem_nhds (exp_pos (-((b:ℝ)+1)))))).exists
  have he' : 0 < ε := he
  exact ⟨ε,he',by simpa [rate,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal he'.le] using hε.le⟩

theorem long_chain (h : ∀ i, Controlled (L i) M τ) (hM : M ≠ ⊤) (hτ : τ ≠ ⊤)
    (hq : (rate M τ).toReal ≤ exp (-((b:ℝ)+1))) {t : Finset (Fin m)}
    (ht : t ∈ families m K b r) :
    law.real (chain L (t.sort (· ≤ ·)) Set.univ Set.univ) ≤
      (rate M 1).toReal * exp ((↑(m/(K*b)) : ℝ) * -((b:ℝ)+1)) := by
  have hc := chain_total h (t.sort (· ≤ ·))
  rw [Finset.length_sort] at hc
  obtain ⟨j,hj⟩ : ∃ j, t.card = j+1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Finset.mem_filter.mp ht).2)
  have he : m/(K*b) ≤ j := by
    have hj' : m/(K*b) < t.card := (Finset.mem_filter.mp ht).2
    omega
  rw [hj,budget_succ] at hc
  have hf : rate M 1 * rate M τ ^ j ≠ ⊤ := (ENNReal.mul_ne_top (rate_finite hM ENNReal.one_ne_top)
    (ENNReal.pow_ne_top (rate_finite hM hτ)))
  apply le_trans (ENNReal.toReal_mono hf hc)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply le_trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hq j)
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by exact_mod_cast he)
    (neg_nonpos.mpr (by positivity)))

theorem families_card (m K b r : ℕ) :
    ((families m K b r).card : ℝ) ≤ exp ((↑(m/K):ℝ) + 1) := by
  have h := (Finset.card_filter_le (column m K r).powerset
    (fun s => m/(K*b) < s.card))
  rw [Finset.card_powerset] at h
  calc
    ((families m K b r).card : ℝ) ≤ 2 ^ (column m K r).card := by exact_mod_cast h
    _ ≤ exp 1 ^ (column m K r).card :=
      pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
    _ ≤ _ := by
      rw [← exp_nat_mul,mul_one]
      exact exp_le_exp.mpr (by exact_mod_cast column_card m K r)

theorem entropy (hk : 0 < K) (hb : 0 < b) (m : ℕ) :
    (↑(m/K):ℝ) + 1 + (↑(m/(K*b)):ℝ) * -((b:ℝ)+1) ≤
      (b:ℝ) + 1 + -((m:ℝ)/(K*b)) := by
  have hd : m/K + 1 ≤ (m/(K*b)+1)*b := by
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hl : m < (m/(K*b) + 1) * (K*b) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk hb)).mp (Nat.lt_succ_self _)
  have h1 : (↑(m/K):ℝ)+1 ≤ ((↑(m/(K*b)):ℝ)+1)*b := by exact_mod_cast hd
  have h2 : (m:ℝ)/(K*b) < (↑(m/(K*b)):ℝ)+1 :=
    (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast hl)
  linarith only [h1,h2]

theorem frequency (h : ∀ i, Controlled (L i) M τ) (hM : M ≠ ⊤) (hτ : τ ≠ ⊤)
    (hk : 0 < K) (hb : 0 < b) (hq : (rate M τ).toReal ≤ exp (-((b:ℝ)+1))) :
    law.real (danger L K b) ≤
      K * (rate M 1).toReal * exp ((b:ℝ)+1) * exp (-((m:ℝ)/(K*b))) := by
  unfold danger
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [mul_assoc (K:ℝ), mul_assoc (K:ℝ)]
  conv_rhs => lhs; rw [← Finset.card_range K]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro r _
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun t ht => long_chain h hM hτ hq ht)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (families_card m K b r) (by positivity)).trans
  rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (entropy hk hb _)) ENNReal.toReal_nonneg

theorem probability (h : ∀ i, Controlled (L i) M τ) (hM : M ≠ ⊤) (hτ : τ ≠ ⊤)
    (hk : 0 < K) (hb : 0 < b) (hq : (rate M τ).toReal ≤ exp (-((b:ℝ)+1)))
    {n lower : ℝ} (hn : 0 < n) (hm : lower*log n ≤ m) :
    law.real (danger L K b) ≤
      K * (rate M 1).toReal * exp ((b:ℝ)+1) * n^(-(lower/(K*b))) := by
  refine (frequency h hM hτ hk hb hq).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [rpow_def_of_pos hn, mul_neg, ← mul_div_assoc, mul_comm (log n)]
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hm (by positivity)))

end Nest

end Coordinates

end Response

end
end KPZ
